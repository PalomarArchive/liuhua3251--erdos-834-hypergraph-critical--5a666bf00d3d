module

public import Erdos834HypergraphCritical

@[expose] public section

/-!
# Erdos834HypergraphCritical (solution)

Restates the `Finset` hypergraph definitions from `Challenge.lean` verbatim and proves
`Erdos834.erdos_834.parts.ii` from `Erdos834HypergraphCritical.Internal`.
-/

namespace Finset

variable {V : Type*} [DecidableEq V]

def IsUniform (H : Finset (Finset V)) (r : ℕ) : Prop := ∀ e ∈ H, e.card = r

def IsProperHypergraphColoring (H : Finset (Finset V)) {C : Type*} (c : V → C) : Prop :=
  ∀ e ∈ H, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y

def HypergraphColorable (H : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, H.IsProperHypergraphColoring c

def HasHypergraphChromaticNumber (H : Finset (Finset V)) (k : ℕ) : Prop :=
  H.HypergraphColorable k ∧ ∀ j < k, ¬ H.HypergraphColorable j

def hypergraphDegree (H : Finset (Finset V)) (v : V) : ℕ := #{e ∈ H | v ∈ e}

end Finset

namespace Erdos834

theorem erdos_834.parts.ii :
    ∃ (n : ℕ) (H : Finset (Finset (Fin n))),
    H.IsUniform 3 ∧ H.HasHypergraphChromaticNumber 3 ∧
      (∀ e ∈ H, (H.erase e).HypergraphColorable 2) ∧
      (∀ v : Fin n, (H.filter (fun e ↦ v ∉ e)).HypergraphColorable 2) ∧
      ∀ v : Fin n, 7 ≤ H.hypergraphDegree v :=
  ⟨9, Erdos834HypergraphCritical.Internal.H,
    Erdos834HypergraphCritical.Internal.H_isUniform,
    ⟨Erdos834HypergraphCritical.Internal.H_threeColorable,
      Erdos834HypergraphCritical.Internal.H_not_colorable_lt_three⟩,
    Erdos834HypergraphCritical.Internal.H_edgeCritical,
    Erdos834HypergraphCritical.Internal.H_vertexCritical,
    Erdos834HypergraphCritical.Internal.H_minDegree⟩

end Erdos834
