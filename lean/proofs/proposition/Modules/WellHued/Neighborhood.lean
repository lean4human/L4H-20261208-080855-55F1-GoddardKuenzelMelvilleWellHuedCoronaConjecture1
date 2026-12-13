import WellHued.Independent

namespace WellHued

open Set SimpleGraph

variable {V : Type} [Fintype V] {G : SimpleGraph V} {I : Set V} {n : ℕ}

structure Sizes (G : SimpleGraph V) (n : ℕ) : Prop where
  one : ∀ I, Maximal G.IsIndepSet I → I.ncard = n
  two : ∀ S, (G.induce S).Colorable 2 → S.ncard ≤ n + 2

theorem Sizes.one_le (h : Sizes G n) (hS : G.IsIndepSet S) : S.ncard ≤ n := by
  obtain ⟨T, hST, hT⟩ := extend hS
  exact (Set.ncard_le_ncard hST).trans_eq (h.one T hT)

theorem Sizes.maximal_of_ncard (h : Sizes G n) (hS : G.IsIndepSet S) (hsize : S.ncard = n) :
    Maximal G.IsIndepSet S := by
  refine ⟨hS, fun T hT hST => ?_⟩
  by_contra hn
  have hlt := Set.ncard_lt_ncard (ssubset_of_subset_not_subset hST hn)
  have hle := h.one_le hT
  omega

theorem neighbors_subset : neighborsIn G I x ⊆ I := fun _ h => h.1

theorem neighbors_nonempty (hI : Maximal G.IsIndepSet I) (hx : x ∉ I) :
    (neighborsIn G I x).Nonempty := (maximal_iff_domination.mp hI).2 x hx

theorem exists_neighborIn (hG : G.Connected) (hI : G.IsIndepSet I) (hcard : 2 ≤ I.ncard)
    (y : I) : ∃ x ∉ I, y.val ∈ neighborsIn G I x := by
  have hother : ∃ z ∈ I, y.val ≠ z := by
    by_contra! h
    have hs : I ⊆ {y.val} := fun z hz => Set.mem_singleton_iff.mpr (h z hz).symm
    have hc := Set.ncard_le_ncard hs
    rw [Set.ncard_singleton] at hc
    omega
  obtain ⟨z, _, hne⟩ := hother
  obtain ⟨x, (hxy : G.Adj y.val x)⟩ := (hG.preconnected y.val z).nonempty_neighborSet_left hne
  exact ⟨x, fun hx => hI y.property hx hxy.ne hxy, y.property, hxy.symm⟩

theorem Sizes.neighbor_bounds (h : Sizes G n) (hI : Maximal G.IsIndepSet I) (hx : x ∉ I) :
    1 ≤ (neighborsIn G I x).ncard ∧ (neighborsIn G I x).ncard ≤ 2 := by
  obtain ⟨J, _, hsub, hJ, heq⟩ := replacement hI hx h.one
  have hd : Disjoint I J := Set.disjoint_left.mpr fun z hz hJ => (hsub hJ).1 hz
  have htwo := h.two (I ∪ J) (colorable_union hI.1 hJ)
  rw [Set.ncard_union_eq hd, h.one I hI, heq] at htwo
  exact ⟨(neighbors_nonempty hI hx).ncard_pos, by omega⟩

theorem Sizes.neighbors_intersect (h : Sizes G n) (hI : Maximal G.IsIndepSet I)
    (hx : x ∉ I) (hy : y ∉ I)
    (hsize : 2 < (neighborsIn G I x).ncard + (neighborsIn G I y).ncard) :
    (neighborsIn G I x ∩ neighborsIn G I y).Nonempty := by
  by_contra hnone
  obtain ⟨X, _, hxsub, hX, hXsize⟩ := replacement hI hx h.one
  obtain ⟨Y, _, hysub, hY, hYsize⟩ := replacement hI hy h.one
  have hXY : Disjoint X Y := Set.disjoint_left.mpr fun z hzX hzY => by
    obtain ⟨t, ht⟩ := neighbors_nonempty hI (hxsub hzX).1
    exact hnone ⟨t, (hxsub hzX).2 ht, (hysub hzY).2 ht⟩
  let A := neighborsIn G I y ∪ X
  let B := (I \ neighborsIn G I y) ∪ Y
  have hA : G.IsIndepSet A := indep_union
    (fun _ hz _ hw => hI.1 hz.1 hw.1) hX (by
      intro z hz w hw hzw
      exact hnone ⟨z, (hxsub hw).2 ⟨hz.1, hzw.symm⟩, hz⟩)
  have hB : G.IsIndepSet B := indep_union
    (fun _ hz _ hw => hI.1 hz.1 hw.1) hY (by
      intro z hz w hw hzw
      exact hz.2 ((hysub hw).2 ⟨hz.1, hzw.symm⟩))
  have heq : A ∪ B = I ∪ (X ∪ Y) := by
    ext z
    simp only [A, B, Set.mem_union, Set.mem_sdiff]
    have hsub : z ∈ neighborsIn G I y → z ∈ I := fun hz => neighbors_subset hz
    tauto
  have hbound := h.two _ (colorable_union hA hB)
  have hd : Disjoint I (X ∪ Y) := Set.disjoint_left.mpr fun z hz hmem =>
    hmem.elim (fun hzX => (hxsub hzX).1 hz) (fun hzY => (hysub hzY).1 hz)
  rw [heq, Set.ncard_union_eq hd, Set.ncard_union_eq hXY, h.one I hI, hXsize, hYsize] at hbound
  omega

theorem Sizes.adj_of_union (h : Sizes G n) (hI : Maximal G.IsIndepSet I) (hx : x ∉ I)
    (hy : y ∉ I) (hsize : 2 < (neighborsIn G I x ∪ neighborsIn G I y).ncard) :
    G.Adj x y := by
  by_contra hxy
  let N := neighborsIn G I x ∪ neighborsIn G I y
  let S := I \ N
  have hS : G.IsIndepSet S := fun _ hz _ hw => hI.1 hz.1 hw.1
  have hxS : ∀ z ∈ S, ¬ G.Adj x z := fun z hz hxz => hz.2 (Or.inl ⟨hz.1, hxz⟩)
  have hyS : ∀ z ∈ insert x S, ¬ G.Adj y z := by
    intro z hz hyz
    rcases hz with rfl | hz
    · exact hxy hyz.symm
    · exact hz.2 (Or.inr ⟨hz.1, hyz⟩)
  obtain ⟨J, hSJ, hJ⟩ := extend (indep_insert (indep_insert hS hxS) hyS)
  have hJI : J ∩ I ⊆ S := by
    intro z hz
    refine ⟨hz.2, ?_⟩
    rintro (hN | hN)
    · exact hJ.1 (hSJ (by simp)) hz.1 hN.2.ne hN.2
    · exact hJ.1 (hSJ (by simp)) hz.1 hN.2.ne hN.2
  have heq : J = (J \ I) ∪ (J ∩ I) := by
    ext z
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have hdJI : Disjoint (J \ I) (J ∩ I) :=
    Set.disjoint_left.mpr fun z hz hz' => hz.2 hz'.2
  have hdIJ : Disjoint I (J \ I) := Set.disjoint_left.mpr fun z hz hz' => hz'.2 hz
  have hJs : (J ∩ I).ncard ≤ S.ncard := Set.ncard_le_ncard hJI
  have hJsize := h.one J hJ
  nth_rw 1 [heq] at hJsize
  rw [Set.ncard_union_eq hdJI] at hJsize
  have hSS := Set.ncard_sdiff_add_ncard_of_subset
    (show N ⊆ I from Set.union_subset neighbors_subset neighbors_subset)
  change S.ncard + N.ncard = I.ncard at hSS
  rw [h.one I hI] at hSS
  have hbound := h.two (I ∪ (J \ I)) (colorable_union hI.1
    (fun _ hz _ hw => hJ.1 hz.1 hw.1))
  rw [Set.ncard_union_eq hdIJ, h.one I hI] at hbound
  change 2 < N.ncard at hsize
  omega

end WellHued
