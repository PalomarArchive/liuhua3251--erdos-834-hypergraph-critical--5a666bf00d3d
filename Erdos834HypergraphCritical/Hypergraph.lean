module

public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Explicit 3-uniform 3-critical hypergraph with minimum degree 7

This module constructs the explicit 3-uniform hypergraph `H` on `Fin 9` with 22 edges
from Ruiliang Li (2025), *On an Erdős–Lovász problem: 3-critical 3-graphs of minimum degree 7*
(arXiv:2512.24850, Section 4.1), and proves:
- every edge of `H` has cardinality 3 (`H_isUniform`),
- every vertex of `Fin 9` has degree at least 7 (`H_minDegree`; in fact `deg(0) = 10` and
  `deg(v) = 7` for `v ≠ 0`),
- `H` admits a proper 3-coloring (`H_threeColorable`),
- `H` admits no proper `j`-coloring for any `j < 3` (`H_not_colorable_lt_three`),
- deleting any edge makes `H` 2-colorable (`H_edgeCritical`), certified by explicit
  2-coloring bitmasks,
- deleting any vertex makes `H` 2-colorable (`H_vertexCritical`), deduced directly from
  `H_minDegree` and `H_edgeCritical`.
-/

namespace Erdos834HypergraphCritical.Internal

/-- Convert a triple of vertices in `Fin 9` into a 3-element hyperedge. -/
def mkEdge (e : Fin 9 × Fin 9 × Fin 9) : Finset (Fin 9) :=
  {e.1, e.2.1, e.2.2}

/-- The 22 edges of Li's 3-uniform 3-critical hypergraph on `Fin 9` (0-indexed),
paired with the 9-bit mask of an explicit 2-coloring in which that edge is the
unique monochromatic edge. -/
def edgeCertList : List ((Fin 9 × Fin 9 × Fin 9) × Nat) :=
  [ ((0, 1, 2), 480), ((0, 1, 8), 60),  ((0, 2, 7), 58),  ((0, 3, 5), 450),
    ((0, 3, 7), 308), ((0, 3, 8), 178), ((0, 4, 6), 418), ((0, 4, 7), 332),
    ((0, 4, 8), 202), ((0, 5, 6), 30),
    ((1, 2, 5), 449), ((1, 2, 6), 417), ((1, 3, 8), 53),  ((1, 4, 8), 77),
    ((1, 5, 6), 29),
    ((2, 3, 7), 51),  ((2, 4, 7), 75),  ((2, 5, 6), 27),
    ((3, 5, 7), 325), ((3, 5, 8), 195),
    ((4, 6, 7), 293), ((4, 6, 8), 163) ]

/-- The list of 22 sorted triples defining the hypergraph `H`. -/
def edgeList : List (Fin 9 × Fin 9 × Fin 9) :=
  edgeCertList.map Prod.fst

/-- The explicit 3-uniform hypergraph `H` on `Fin 9`. -/
def H : Finset (Finset (Fin 9)) :=
  (edgeList.map mkEdge).toFinset

theorem mem_H_iff {e : Finset (Fin 9)} :
    e ∈ H ↔ ∃ t ∈ edgeList, mkEdge t = e := by
  simp [H]

theorem edgeList_sorted :
    ∀ t ∈ edgeList, t.1 < t.2.1 ∧ t.2.1 < t.2.2 := by
  decide

theorem edgeList_nodup : edgeList.Nodup := by
  decide

theorem mkEdge_eq_of_sorted {t₁ t₂ : Fin 9 × Fin 9 × Fin 9}
    (h₁ : t₁.1 < t₁.2.1 ∧ t₁.2.1 < t₁.2.2)
    (h₂ : t₂.1 < t₂.2.1 ∧ t₂.2.1 < t₂.2.2)
    (heq : mkEdge t₁ = mkEdge t₂) : t₁ = t₂ := by
  rcases t₁ with ⟨a₁, b₁, c₁⟩
  rcases t₂ with ⟨a₂, b₂, c₂⟩
  dsimp only at h₁ h₂
  have hmem : ∀ x : Fin 9, (x = a₁ ∨ x = b₁ ∨ x = c₁) ↔ (x = a₂ ∨ x = b₂ ∨ x = c₂) := by
    intro x
    have hx : x ∈ mkEdge (a₁, b₁, c₁) ↔ x ∈ mkEdge (a₂, b₂, c₂) := by rw [heq]
    simpa only [mkEdge, Finset.mem_insert, Finset.mem_singleton] using hx
  have ha₁ : a₁ = a₂ ∨ a₁ = b₂ ∨ a₁ = c₂ := (hmem a₁).mp (Or.inl rfl)
  have ha₂ : a₂ = a₁ ∨ a₂ = b₁ ∨ a₂ = c₁ := (hmem a₂).mpr (Or.inl rfl)
  have hb₁ : b₁ = a₂ ∨ b₁ = b₂ ∨ b₁ = c₂ := (hmem b₁).mp (Or.inr (Or.inl rfl))
  have hc₁ : c₁ = a₂ ∨ c₁ = b₂ ∨ c₁ = c₂ := (hmem c₁).mp (Or.inr (Or.inr rfl))
  have hc₂ : c₂ = a₁ ∨ c₂ = b₁ ∨ c₂ = c₁ := (hmem c₂).mpr (Or.inr (Or.inr rfl))
  have ha : a₁ = a₂ := by omega
  subst ha
  have hc : c₁ = c₂ := by omega
  subst hc
  have hb : b₁ = b₂ := by omega
  subst hb
  rfl

/-- Every edge of `H` has cardinality 3. -/
theorem H_isUniform : ∀ e ∈ H, e.card = 3 := by
  intro e he
  rw [mem_H_iff] at he
  obtain ⟨t, ht, rfl⟩ := he
  have hs := edgeList_sorted t ht
  exact Finset.card_triple_eq_three_iff.mpr
    ⟨fun h => Nat.ne_of_lt hs.1 (congrArg Fin.val h),
     fun h => Nat.ne_of_lt (Nat.lt_trans hs.1 hs.2) (congrArg Fin.val h),
     fun h => Nat.ne_of_lt hs.2 (congrArg Fin.val h)⟩

theorem edgeList_deg_ge_seven :
    ∀ v : Fin 9,
      7 ≤ (edgeList.filter (fun t => decide (t.1 = v ∨ t.2.1 = v ∨ t.2.2 = v))).length := by
  decide

/-- Every vertex in `Fin 9` has degree at least 7 in `H`. -/
theorem H_minDegree : ∀ v : Fin 9, 7 ≤ (H.filter (fun e => v ∈ e)).card := by
  intro v
  let p : Fin 9 × Fin 9 × Fin 9 → Bool := fun t => decide (t.1 = v ∨ t.2.1 = v ∨ t.2.2 = v)
  let L : List (Fin 9 × Fin 9 × Fin 9) := edgeList.filter p
  have hL_nodup : L.Nodup := edgeList_nodup.filter p
  have hcard : L.toFinset.card = L.length := List.toFinset_card_of_nodup hL_nodup
  have hmaps : Set.MapsTo mkEdge (L.toFinset : Set (Fin 9 × Fin 9 × Fin 9))
      ((H.filter (fun e => v ∈ e) : Finset (Finset (Fin 9))) : Set (Finset (Fin 9))) := by
    intro t ht
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at ht
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨mem_H_iff.mpr ⟨t, ht.1, rfl⟩, ?_⟩
    have hv : t.1 = v ∨ t.2.1 = v ∨ t.2.2 = v := of_decide_eq_true ht.2
    rcases hv with rfl | rfl | rfl <;> simp [mkEdge]
  have hinj : Set.InjOn mkEdge (L.toFinset : Set (Fin 9 × Fin 9 × Fin 9)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at ht₁ ht₂
    exact mkEdge_eq_of_sorted (edgeList_sorted t₁ ht₁.1) (edgeList_sorted t₂ ht₂.1) heq
  have hle : L.toFinset.card ≤ (H.filter (fun e => v ∈ e)).card :=
    Finset.card_le_card_of_injOn mkEdge hmaps hinj
  exact (edgeList_deg_ge_seven v).trans (hcard ▸ hle)

/-- Explicit proper 3-coloring of `H`. -/
def col3 (v : Fin 9) : Fin 3 :=
  match v.val with
  | 0 | 1 | 3 | 4 => 0
  | 2 | 5 | 7 | 8 => 1
  | _ => 2

theorem edgeList_col3_proper :
    ∀ t ∈ edgeList,
      col3 t.1 ≠ col3 t.2.1 ∨ col3 t.1 ≠ col3 t.2.2 ∨ col3 t.2.1 ≠ col3 t.2.2 := by
  decide

/-- `H` admits a proper 3-coloring. -/
theorem H_threeColorable :
    ∃ c : Fin 9 → Fin 3, ∀ e ∈ H, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y := by
  refine ⟨col3, fun e he => ?_⟩
  rw [mem_H_iff] at he
  obtain ⟨⟨a, b, c⟩, ht, rfl⟩ := he
  rcases edgeList_col3_proper (a, b, c) ht with h | h | h
  · exact ⟨a, by simp [mkEdge], b, by simp [mkEdge], h⟩
  · exact ⟨a, by simp [mkEdge], c, by simp [mkEdge], h⟩
  · exact ⟨b, by simp [mkEdge], c, by simp [mkEdge], h⟩

/-- Normalized Boolean 2-coloring of `Fin 9` with vertex `0` assigned `false`. -/
def mkColorFun (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (v : Fin 9) : Bool :=
  match v.val with
  | 0 => false
  | 1 => b1
  | 2 => b2
  | 3 => b3
  | 4 => b4
  | 5 => b5
  | 6 => b6
  | 7 => b7
  | _ => b8

/-- Exhaustive kernel verification over all `2^8 = 256` normalized 2-colorings. -/
theorem all_bool_have_mono :
    ∀ b1 b2 b3 b4 b5 b6 b7 b8 : Bool,
      ∃ t ∈ edgeList,
        mkColorFun b1 b2 b3 b4 b5 b6 b7 b8 t.1 = mkColorFun b1 b2 b3 b4 b5 b6 b7 b8 t.2.1 ∧
        mkColorFun b1 b2 b3 b4 b5 b6 b7 b8 t.2.1 = mkColorFun b1 b2 b3 b4 b5 b6 b7 b8 t.2.2 := by
  decide

theorem fin2_bne_eq_iff :
    ∀ a b z : Fin 2, (decide (a ≠ z) = decide (b ≠ z)) ↔ a = b := by
  decide

/-- `H` is not 2-colorable. -/
theorem H_not_twoColorable :
    ∀ c : Fin 9 → Fin 2, ¬ (∀ e ∈ H, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y) := by
  intro c hc
  let b : Fin 9 → Bool := fun v => decide (c v ≠ c 0)
  have hb0 : b 0 = false := by simp [b]
  have hf : mkColorFun (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) = b := by
    funext ⟨v, hv⟩
    match v, hv with
    | 0, _ => exact hb0.symm
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | 5, _ => rfl
    | 6, _ => rfl
    | 7, _ => rfl
    | 8, _ => rfl
    | _ + 9, hv => omega
  obtain ⟨⟨u, v, w⟩, ht, huv, hvw⟩ :=
    all_bool_have_mono (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8)
  rw [hf] at huv hvw
  have hc_uv : c u = c v := (fin2_bne_eq_iff (c u) (c v) (c 0)).mp huv
  have hc_vw : c v = c w := (fin2_bne_eq_iff (c v) (c w) (c 0)).mp hvw
  have he : mkEdge (u, v, w) ∈ H := mem_H_iff.mpr ⟨(u, v, w), ht, rfl⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hc _ he
  simp only [mkEdge, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact hxy rfl
  · exact hxy hc_uv
  · exact hxy (hc_uv.trans hc_vw)
  · exact hxy hc_uv.symm
  · exact hxy rfl
  · exact hxy hc_vw
  · exact hxy (hc_uv.trans hc_vw).symm
  · exact hxy hc_vw.symm
  · exact hxy rfl

/-- `H` admits no proper `j`-coloring for any `j < 3`. -/
theorem H_not_colorable_lt_three :
    ∀ j < 3, ¬ (∃ c : Fin 9 → Fin j, ∀ e ∈ H, ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y) := by
  intro j hj
  match j, hj with
  | 0, _ =>
    rintro ⟨c, _⟩
    exact Fin.elim0 (c 0)
  | 1, _ =>
    rintro ⟨c, hc⟩
    have he0 : mkEdge (0, 1, 2) ∈ H := mem_H_iff.mpr ⟨(0, 1, 2), by decide, rfl⟩
    obtain ⟨x, _, y, _, hne⟩ := hc _ he0
    exact hne (Fin.ext (by omega))
  | 2, _ =>
    rintro ⟨c, hc⟩
    exact H_not_twoColorable c hc
  | _ + 3, hj =>
    omega

/-- Decode a 9-bit mask into a 2-coloring of `Fin 9`. -/
def maskColor (m : Nat) (v : Fin 9) : Fin 2 :=
  if (m / 2 ^ v.val) % 2 = 1 then 1 else 0

theorem edgeCertList_valid :
    ∀ p ∈ edgeCertList, ∀ t' ∈ edgeList, t' ≠ p.1 →
      maskColor p.2 t'.1 ≠ maskColor p.2 t'.2.1 ∨
      maskColor p.2 t'.1 ≠ maskColor p.2 t'.2.2 ∨
      maskColor p.2 t'.2.1 ≠ maskColor p.2 t'.2.2 := by
  decide

/-- Deleting any edge from `H` yields a 2-colorable hypergraph. -/
theorem H_edgeCritical :
    ∀ e ∈ H, ∃ c : Fin 9 → Fin 2,
      ∀ e' ∈ H.erase e, ∃ x ∈ e', ∃ y ∈ e', c x ≠ c y := by
  intro e he
  rw [mem_H_iff] at he
  obtain ⟨t, ht, rfl⟩ := he
  rw [edgeList, List.mem_map] at ht
  obtain ⟨⟨t₀, m⟩, hp, rfl⟩ := ht
  refine ⟨maskColor m, fun e' he' => ?_⟩
  rw [Finset.mem_erase] at he'
  obtain ⟨hne, he'H⟩ := he'
  rw [mem_H_iff] at he'H
  obtain ⟨t', ht', rfl⟩ := he'H
  have ht_ne : t' ≠ t₀ := fun h => hne (congrArg mkEdge h)
  rcases edgeCertList_valid (t₀, m) hp t' ht' ht_ne with h | h | h
  · exact ⟨t'.1, by simp [mkEdge], t'.2.1, by simp [mkEdge], h⟩
  · exact ⟨t'.1, by simp [mkEdge], t'.2.2, by simp [mkEdge], h⟩
  · exact ⟨t'.2.1, by simp [mkEdge], t'.2.2, by simp [mkEdge], h⟩

/-- Deleting any vertex (and all incident edges) from `H` yields a 2-colorable hypergraph. -/
theorem H_vertexCritical :
    ∀ v : Fin 9, ∃ c : Fin 9 → Fin 2,
      ∀ e ∈ H.filter (fun e => v ∉ e), ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y := by
  intro v
  have hpos : 0 < (H.filter (fun e => v ∈ e)).card :=
    Nat.lt_of_lt_of_le (by decide : 0 < 7) (H_minDegree v)
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at he₀
  obtain ⟨c, hc⟩ := H_edgeCritical e₀ he₀.1
  refine ⟨c, fun e he => ?_⟩
  rw [Finset.mem_filter] at he
  apply hc e
  rw [Finset.mem_erase]
  exact ⟨fun h => he.2 (h ▸ he₀.2), he.1⟩

end Erdos834HypergraphCritical.Internal
