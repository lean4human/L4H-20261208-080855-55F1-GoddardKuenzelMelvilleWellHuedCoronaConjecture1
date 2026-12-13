import Mathlib

namespace WellHued

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}
variable {I J S T : Set V}

theorem colorable_one_iff : (G.induce S).Colorable 1 ↔ G.IsIndepSet S := by
  constructor
  · rintro ⟨c⟩ x hx y hy _ hxy
    exact (c.valid (show (G.induce S).Adj ⟨x,hx⟩ ⟨y,hy⟩ from hxy)) (Subsingleton.elim _ _)
  · intro h
    refine ⟨Coloring.mk (fun _ => 0) ?_⟩
    intro x y hxy
    have hadj : G.Adj x y := hxy
    exact (h x.property y.property hadj.ne hadj).elim

theorem colorable_union (hS : G.IsIndepSet S) (hT : G.IsIndepSet T) :
    (G.induce (S ∪ T)).Colorable 2 := by
  classical
  refine ⟨Coloring.mk (fun v => if v.val ∈ S then 0 else 1) ?_⟩
  intro x y hxy
  have hadj : G.Adj x y := hxy
  by_cases hx : x.val ∈ S <;> by_cases hy : y.val ∈ S
  · exact (hS hx hy hadj.ne hadj).elim
  · simp [hx, hy]
  · simp [hx, hy]
  · have hx' : x.val ∈ T := x.property.resolve_left hx
    have hy' : y.val ∈ T := y.property.resolve_left hy
    exact (hT hx' hy' hadj.ne hadj).elim

theorem indep_insert (hS : G.IsIndepSet S) (hx : ∀ y ∈ S, ¬ G.Adj x y) :
    G.IsIndepSet (insert x S) := by
  intro a ha b hb hab
  rcases ha with rfl | ha
  · rcases hb with rfl | hb
    · exact fun h => hab rfl
    · exact hx _ hb
  · rcases hb with rfl | hb
    · exact fun h => hx _ ha h.symm
    · exact hS ha hb hab

theorem indep_union (hS : G.IsIndepSet S) (hT : G.IsIndepSet T)
    (cross : ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y) : G.IsIndepSet (S ∪ T) := by
  intro x hx y hy hne
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hS hx hy hne
  · exact cross _ hx _ hy
  · exact fun h => cross _ hy _ hx h.symm
  · exact hT hx hy hne

variable [Fintype V]

theorem extend {P : Set V → Prop} (h : P S) :
    ∃ T, S ⊆ T ∧ Maximal P T :=
  (Set.toFinite {T | P T}).exists_le_maximal h

theorem maximal_iff_domination :
    Maximal G.IsIndepSet I ↔ G.IsIndepSet I ∧ ∀ x ∉ I, ∃ y ∈ I, G.Adj x y := by
  constructor
  · intro h
    refine ⟨h.1, fun x hx => ?_⟩
    by_contra! hnone
    exact hx (h.2 (indep_insert h.1 hnone) (Set.subset_insert x I) (Set.mem_insert x I))
  · rintro ⟨hI, hdom⟩
    refine ⟨hI, fun S hS his x hx => ?_⟩
    by_contra hnone
    obtain ⟨y, hy, hxy⟩ := hdom x hnone
    exact hS hx (his hy) hxy.ne hxy

theorem maximal_one (h : Maximal G.IsIndepSet I) :
    Maximal (fun T => (G.induce T).Colorable 1) I :=
  ⟨colorable_one_iff.mpr h.1, fun _ hT => h.2 (colorable_one_iff.mp hT)⟩

theorem all_colorable_le {k bound : ℕ} (h : ∀ T, Maximal (fun U => (G.induce U).Colorable k) T →
    T.ncard = bound) (hS : (G.induce S).Colorable k) : S.ncard ≤ bound := by
  obtain ⟨T, hST, hT⟩ := extend (P := fun U => (G.induce U).Colorable k) hS
  exact (Set.ncard_le_ncard hST).trans_eq (h T hT)

def neighborsIn (G : SimpleGraph V) (I : Set V) (x : V) : Set V :=
  {y ∈ I | G.Adj x y}

def related (G : SimpleGraph V) (I : Set V) (x : V) : Set V :=
  {y | y ∉ I ∧ neighborsIn G I y ⊆ neighborsIn G I x}

theorem replacement (hI : Maximal G.IsIndepSet I) (hx : x ∉ I)
    (hsizes : ∀ T, Maximal G.IsIndepSet T → T.ncard = n) :
    ∃ J : Set V, x ∈ J ∧ J ⊆ related G I x ∧
      G.IsIndepSet J ∧ J.ncard = (neighborsIn G I x).ncard := by
  classical
  let P : Set V → Prop := fun J => J ⊆ related G I x ∧ G.IsIndepSet J
  have hstart : P {x} := by
    refine ⟨?_, ?_⟩
    · simpa [related] using hx
    · simp [SimpleGraph.isIndepSet_iff]
  obtain ⟨J, hxj, hj⟩ := extend hstart
  have hxJ : x ∈ J := hxj (by simp)
  obtain ⟨hsub, hJ⟩ := hj.1
  let K := I \ neighborsIn G I x
  have hK : G.IsIndepSet K := fun _ hy _ hz => hI.1 hy.1 hz.1
  have hcross : ∀ y ∈ K, ∀ z ∈ J, ¬ G.Adj y z := by
    intro y hy z hz hadj
    exact hy.2 ((hsub hz).2 ⟨hy.1, hadj.symm⟩)
  have hmax : Maximal G.IsIndepSet (K ∪ J) := by
    apply maximal_iff_domination.mpr
    refine ⟨indep_union hK hJ hcross, fun y hy => ?_⟩
    by_cases hyI : y ∈ I
    · have hyN : y ∈ neighborsIn G I x := by
        by_contra hn
        exact hy (Or.inl ⟨hyI, hn⟩)
      exact ⟨x, Or.inr hxJ, hyN.2.symm⟩
    · by_cases hyr : y ∈ related G I x
      · by_contra! hnone
        have hnew : P (insert y J) := ⟨Set.insert_subset hyr hsub,
          indep_insert hJ (fun z hz => hnone z (Or.inr hz))⟩
        exact hy (Or.inr (hj.2 hnew (Set.subset_insert y J) (Set.mem_insert y J)))
      · have hnot : ¬ neighborsIn G I y ⊆ neighborsIn G I x := fun h => hyr ⟨hyI, h⟩
        obtain ⟨z, hz, hzn⟩ := Set.not_subset.mp hnot
        exact ⟨z, Or.inl ⟨hz.1, hzn⟩, hz.2⟩
  have hd : Disjoint K J := Set.disjoint_left.mpr fun y hy hz => (hsub hz).1 hy.1
  have hcount := hsizes (K ∪ J) hmax
  rw [Set.ncard_union_eq hd] at hcount
  have hdiff := Set.ncard_sdiff_add_ncard_of_subset (show neighborsIn G I x ⊆ I from fun _ h => h.1)
  have hcard := hsizes I hI
  change K.ncard + (neighborsIn G I x).ncard = I.ncard at hdiff
  exact ⟨J, hxJ, hsub, hJ, by omega⟩

end WellHued
