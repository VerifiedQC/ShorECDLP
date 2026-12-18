import ShorECDLP.Challenge.DistributedTiming

/-!
# Occupancy and timing for three published aggregate estimates

Inputs come from arXiv:2612.13694v1 §I.2, Figure 1 and Table 2. Times
are in microseconds throughout. The paper supplies rounded estimates.
This report uses the distributed clock maximum without constructing
a circuit, assigning a success probability, or producing a judge score.
-/

namespace ShorECDLP.Distributed.FleetReport

theorem finish_bounds {nodes : List (List Wire)} {s : Clocks} {lo hi : Nat}
    (hne : nodes ≠ []) (h : ∀ ws ∈ nodes, lo ≤ s ws ∧ s ws ≤ hi) :
    lo ≤ finish nodes s ∧ finish nodes s ≤ hi := by
  constructor
  · cases nodes with
    | nil => exact (hne rfl).elim
    | cons ws rest =>
      exact le_trans (h ws (by simp)).1 (Nat.le_max_left _ _)
  · clear hne
    induction nodes with
    | nil => exact Nat.zero_le _
    | cons ws rest ih =>
      exact max_le (h ws (by simp)).2 (ih fun v hv => h v (List.mem_cons_of_mem _ hv))

theorem finish_eq_of_constant {nodes : List (List Wire)} {s : Clocks} {t : Nat}
    (hne : nodes ≠ []) (h : ∀ ws ∈ nodes, s ws = t) :
    finish nodes s = t := by
  have bounds := finish_bounds (s := s) (lo := t) (hi := t) hne
    (fun ws hw => ⟨(h ws hw).ge, (h ws hw).le⟩)
  exact le_antisymm bounds.2 bounds.1

inductive Profile where
  | single
  | shared
  | independent
  deriving Repr, DecidableEq

def profiles := [Profile.single, .shared, .independent]

def Profile.nodes : Profile → Nat
  | .single => 1
  | .shared => 13
  | .independent => 37

/-- A quantum interconnect is specified without a total Bell-pair budget. -/
def Profile.bellPairs : Profile → Option Nat
  | .shared => none
  | _ => some 0

def qubitsPerNode : Nat := 1457

/-- Price the paper's reported window, without converting Toffolis to T gates. -/
def windowUs : Nat := (1200000 + 196608) * 15

def Profile.onlineUs (p : Profile) : Nat :=
  (match p with
    | .single => 13
    | _ => 1) * windowUs

/-- Distinct clock keys only. The singleton labels carry no capacity claim. -/
def Profile.keys (p : Profile) : List (List Wire) :=
  (List.range p.nodes).map fun i => [i]

theorem Profile.nonempty (p : Profile) : p.keys ≠ [] := by cases p <;> decide

structure Usage where
  elapsedUs : Nat
  machineUs : Nat
  qubitUs : Nat
  deriving Repr, DecidableEq

/-- All machines are reserved until the last node finishes. The remaining
tail contributes to elapsed time only. -/
def usage (p : Profile) (reservedUs tailUs : Nat) : Usage :=
  ⟨reservedUs + tailUs, p.nodes * reservedUs, qubitsPerNode * (p.nodes * reservedUs)⟩

/-- The extra hold on each node is the net delay after any overlap. -/
def project (p : Profile) (hold : Clocks) (tailUs : Nat) : Usage :=
  usage p (finish p.keys (fun ws => p.onlineUs + hold ws)) tailUs

def scenario (p : Profile) (holdUs tailUs : Nat) : Usage :=
  project p (fun _ => holdUs) tailUs

theorem scenario_eq (p : Profile) (holdUs tailUs : Nat) :
    scenario p holdUs tailUs = usage p (p.onlineUs + holdUs) tailUs := by
  unfold scenario project
  rw [finish_eq_of_constant p.nonempty (t := p.onlineUs + holdUs) (fun _ _ => rfl)]

/-- Compare like units independently. -/
def Usage.Within (a b : Usage) : Prop :=
  a.elapsedUs ≤ b.elapsedUs ∧ a.machineUs ≤ b.machineUs ∧ a.qubitUs ≤ b.qubitUs

private theorem usage_mono (p : Profile) {r₁ r₂ t₁ t₂ : Nat}
    (hr : r₁ ≤ r₂) (ht : t₁ ≤ t₂) :
    (usage p r₁ t₁).Within (usage p r₂ t₂) :=
  let hm := Nat.mul_le_mul_left p.nodes hr
  ⟨Nat.add_le_add hr ht, hm, Nat.mul_le_mul_left qubitsPerNode hm⟩

/-- Uniform lower and upper scenarios enclose every heterogeneous schedule
satisfying the supplied intervals. This bound is conditional on those intervals. -/
theorem projection_bounds (p : Profile) (hold : Clocks) (tailUs : Nat)
    {hlo hhi tlo thi : Nat}
    (hh : ∀ ws ∈ p.keys, hlo ≤ hold ws ∧ hold ws ≤ hhi)
    (ht : tlo ≤ tailUs ∧ tailUs ≤ thi) :
    (scenario p hlo tlo).Within (project p hold tailUs) ∧
    (project p hold tailUs).Within (scenario p hhi thi) := by
  have h := finish_bounds (s := fun ws => p.onlineUs + hold ws)
    (lo := p.onlineUs + hlo) (hi := p.onlineUs + hhi) p.nonempty
    (fun ws hw => ⟨Nat.add_le_add_left (hh ws hw).1 _, Nat.add_le_add_left (hh ws hw).2 _⟩)
  rw [scenario_eq, scenario_eq]
  exact ⟨usage_mono p h.1 ht.1, usage_mono p h.2 ht.2⟩

theorem nominal (p : Profile) :
    scenario p 0 0 = match p with
    | .single => ⟨272338560, 272338560, 396797281920⟩
    | .shared => ⟨20949120, 272338560, 396797281920⟩
    | .independent => ⟨20949120, 775117440, 1129346110080⟩ := by
  rw [scenario_eq]
  cases p <;> decide

/-- Holding the fleet for the same additional time changes the comparison.
Post-release work never consumes machine time. -/
theorem shared_extra_machineUs (holdUs tailUs : Nat) :
    (scenario .shared holdUs tailUs).machineUs =
      (scenario .single holdUs tailUs).machineUs + 12 * holdUs := by
  have cost (p : Profile) : (scenario p holdUs tailUs).machineUs =
      p.nodes * (p.onlineUs + holdUs) :=
    congrArg Usage.machineUs (scenario_eq p holdUs tailUs)
  have arithmetic (w h : Nat) : 13 * (1 * w + h) = 1 * (13 * w + h) + 12 * h := by omega
  exact (cost .shared).trans ((arithmetic windowUs holdUs).trans
    (congrArg (fun x => x + 12 * holdUs) (cost .single).symm))

private def seconds (us : Nat) : String :=
  let frac := toString (us % 1000000)
  toString (us / 1000000) ++ "." ++ String.ofList (List.replicate (6 - frac.length) '0') ++ frac

private def label : Profile → String
  | .single => "single"
  | .shared => "shared"
  | .independent => "independent"

def baselineCsv : String :=
  let header := "profile,nodes,logical_qubits_per_node,fleet_logical_qubits," ++
    "cross_node_bell_pairs,total_t_gates,window_seconds,machine_seconds,logical_qubit_seconds"
  let rows := profiles.map fun p =>
    let u := scenario p 0 0
    String.intercalate "," ([label p, toString p.nodes, toString qubitsPerNode,
      toString (p.nodes * qubitsPerNode), (p.bellPairs.map toString).getD "unknown",
      "unknown", seconds u.elapsedUs, seconds u.machineUs, seconds u.qubitUs])
  String.intercalate "\n" (header :: rows)

private def boundsCsv (hlo hhi tlo thi : Nat) : String :=
  let header := "profile,elapsed_min_s,elapsed_max_s,machine_min_s,machine_max_s," ++
    "logical_qubit_min_s,logical_qubit_max_s"
  let rows := profiles.map fun p =>
    let lo := scenario p hlo tlo
    let hi := scenario p hhi thi
    String.intercalate "," ([label p, seconds lo.elapsedUs, seconds hi.elapsedUs,
      seconds lo.machineUs, seconds hi.machineUs, seconds lo.qubitUs, seconds hi.qubitUs])
  String.intercalate "\n" (header :: rows)

/-- CLI values represent additional non-overlapping microseconds, never scores. -/
def report : List String → Except String String
  | [] => .ok baselineCsv
  | ["--extra-us", a, b, c, d] => do
      let some [hlo, hhi, tlo, thi] := ([a, b, c, d] : List String).mapM String.toNat?
        | throw "Delays must be nonnegative whole microseconds."
      if hlo > hhi || tlo > thi then throw "A delay minimum exceeds its maximum."
      return boundsCsv hlo hhi tlo thi
  | _ => .error "Usage: fleet-report.sh [--extra-us HOLD_MIN HOLD_MAX TAIL_MIN TAIL_MAX]"

#guard !(report (["--extra-us", "2", "1", "0", "0"])).isOk
#guard !(report (["--extra-us", "0", "0", "1", "0"])).isOk
#guard !(report (["--extra-us", "0", "0", "-1", "0"])).isOk
#guard !(report (["--extra-us", "0", "1"])).isOk

end ShorECDLP.Distributed.FleetReport
