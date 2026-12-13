import Target
import WellHued.SingleNeighbors

namespace WellHued

open Set SimpleGraph

variable {V : Type} [Fintype V] {G : SimpleGraph V} {I : Set V} {n : ℕ}

theorem Sizes.outside_clique (h : Sizes G n) (hG : G.Connected) (hn : 3 ≤ n)
    (hI : Maximal G.IsIndepSet I) (hs : ∀ x ∉ I, (neighborsIn G I x).ncard = 1)
    (hx : x ∉ I) (hy : y ∉ I) (hxy : x ≠ y) : G.Adj x y := by
  by_contra hnon
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp (hs x hx)
  obtain ⟨b, hb⟩ := Set.ncard_eq_one.mp (hs y hy)
  have hab : a ≠ b := fun he => hnon (h.adj_of_singleton hI hx hy hxy ha (he ▸ hb))
  have hcI : 2 ≤ I.ncard := by rw [h.one I hI]; omega
  have hmore : ∃ c ∈ I, c ∉ ({a,b} : Set V) := by
    by_contra! hsub
    have hle := Set.ncard_le_ncard (show I ⊆ {a,b} from fun v hv => hsub v hv)
    rw [Set.ncard_pair hab, h.one I hI] at hle
    omega
  obtain ⟨c, hc, hcn⟩ := hmore
  obtain ⟨z, hz, hcz⟩ := exists_neighborIn hG hI.1 hcI ⟨c,hc⟩
  have hza : neighborsIn G I z = {c} := by
    obtain ⟨d, hd⟩ := Set.ncard_eq_one.mp (hs z hz)
    have hcd : c = d := Set.mem_singleton_iff.mp (hd ▸ hcz)
    exact hcd.symm ▸ hd
  have hcx : ¬ G.Adj x c := fun hadj => hcn (Or.inl (Set.mem_singleton_iff.mp (ha ▸
    (show c ∈ neighborsIn G I x from ⟨hc, hadj⟩))))
  have hcy : ¬ G.Adj y c := fun hadj => hcn (Or.inr (Set.mem_singleton_iff.mp (hb ▸
    (show c ∈ neighborsIn G I y from ⟨hc, hadj⟩))))
  let A := insert z (I \ {c})
  let B := ({c,x,y} : Set V)
  have hA : G.IsIndepSet A := indep_insert (fun _ hu _ hv => hI.1 hu.1 hv.1)
    (fun t ht hzt => ht.2 (hza ▸ (show t ∈ neighborsIn G I z from ⟨ht.1, hzt⟩)))
  have hB : G.IsIndepSet B := by
    apply indep_insert (indep_insert (by simp [SimpleGraph.isIndepSet_iff]) ?_) ?_
    · intro t ht
      have hty : t = y := ht
      subst t
      exact hnon
    · intro t ht hct
      rcases ht with he | he
      · subst t
        exact hcx hct.symm
      · have hty : t = y := he
        subst t
        exact hcy hct.symm
  have hzx : z ≠ x := fun he => by subst z; exact hcx hcz.2
  have hzy : z ≠ y := fun he => by subst z; exact hcy hcz.2
  have heq : A ∪ B = insert x (insert y (insert z I)) := by
    ext t
    simp only [A, B, Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    by_cases he : t = c
    · subst t
      simp [hc]
    · simp [he]
      tauto
  have hle := h.two _ (colorable_union hA hB)
  rw [heq, Set.ncard_insert_of_notMem (show x ∉ insert y (insert z I) from
      fun hm => hm.elim hxy (fun ht => ht.elim hzx.symm hx)),
    Set.ncard_insert_of_notMem (show y ∉ insert z I from fun hm => hm.elim hzy.symm hy),
    Set.ncard_insert_of_notMem hz, h.one I hI] at hle
  omega

theorem triangle_not_two {S : Set V} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) :
    ¬ (G.induce S).Colorable 2 := by
  rintro ⟨c⟩
  have h1 := c.valid (show (G.induce S).Adj ⟨x,hx⟩ ⟨y,hy⟩ from hxy)
  have h2 := c.valid (show (G.induce S).Adj ⟨x,hx⟩ ⟨z,hz⟩ from hxz)
  have h3 := c.valid (show (G.induce S).Adj ⟨y,hy⟩ ⟨z,hz⟩ from hyz)
  have h1' : (c ⟨x,hx⟩).val ≠ (c ⟨y,hy⟩).val := fun h => h1 (Fin.ext h)
  have h2' : (c ⟨x,hx⟩).val ≠ (c ⟨z,hz⟩).val := fun h => h2 (Fin.ext h)
  have h3' : (c ⟨y,hy⟩).val ≠ (c ⟨z,hz⟩).val := fun h => h3 (Fin.ext h)
  omega

theorem Sizes.outside_unique (h : Sizes G n) (hI : Maximal G.IsIndepSet I)
    (hsize : ∀ S, Maximal (fun T => (G.induce T).Colorable 2) S → S.ncard = n + 2)
    (hcq : ∀ ⦃x y : V⦄, x ∉ I → y ∉ I → x ≠ y → G.Adj x y)
    (hx : x ∉ I) (hy : y ∉ I)
    (ha : neighborsIn G I x = {a}) (hb : neighborsIn G I y = {a}) : x = y := by
  by_contra hne
  let K := I \ {a}
  let S := insert y (insert x K)
  have hS : (G.induce S).Colorable 2 := by
    have hA : G.IsIndepSet (insert x K) :=
      indep_insert (fun _ hu _ hv => hI.1 hu.1 hv.1) (fun t ht hxt =>
        ht.2 (ha ▸ (show t ∈ neighborsIn G I x from ⟨ht.1, hxt⟩)))
    have hB : G.IsIndepSet ({y} : Set V) := by simp [SimpleGraph.isIndepSet_iff]
    have heq : insert x K ∪ {y} = S := by ext t; simp [S]
    rw [← heq]
    exact colorable_union hA hB
  have hxS : x ∈ S := by simp [S]
  have hyS : y ∈ S := by simp [S]
  have haI : a ∈ I := neighbors_subset (ha.symm ▸ Set.mem_singleton a)
  have hxy := hcq hx hy hne
  have hmax : Maximal (fun T => (G.induce T).Colorable 2) S := by
    refine ⟨hS, fun T hT hST t ht => ?_⟩
    by_contra hnot
    have hty : t ≠ y := fun he => hnot (he.symm ▸ hyS)
    have htx : t ≠ x := fun he => hnot (he.symm ▸ hxS)
    by_cases htI : t ∈ I
    · have hta : t = a := by
        by_contra hta
        exact hnot (Or.inr (Or.inr ⟨htI, Set.mem_singleton_iff.not.mpr hta⟩))
      subst t
      have hax := (show a ∈ neighborsIn G I x from ha.symm ▸ Set.mem_singleton a).2
      have hay := (show a ∈ neighborsIn G I y from hb.symm ▸ Set.mem_singleton a).2
      exact triangle_not_two (hST hxS) (hST hyS) ht hxy hax hay hT
    · exact triangle_not_two (hST hxS) (hST hyS) ht hxy
        (hcq hx htI htx.symm) (hcq hy htI hty.symm) hT
  have hm := hsize S hmax
  have hK := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr haI)
  rw [Set.ncard_singleton, h.one I hI] at hK
  change K.ncard + 1 = n at hK
  rw [Set.ncard_insert_of_notMem (show y ∉ insert x K from fun hm => hm.elim (Ne.symm hne)
      (fun ht => hy ht.1)),
    Set.ncard_insert_of_notMem (show x ∉ K from fun ht => hx ht.1)] at hm
  omega

theorem Sizes.corona_iso (h : Sizes G n) (hG : G.Connected) (hn : 3 ≤ n)
    (hsize : ∀ S, Maximal (fun T => (G.induce T).Colorable 2) S → S.ncard = n + 2) :
    Nonempty (G ≃g WellHuedCorona.completeCorona n) := by
  classical
  obtain ⟨I, hI, hsingle⟩ := h.single_neighbors hG hn
  let O := Iᶜ
  have hclique : ∀ ⦃x y : V⦄, x ∉ I → y ∉ I → x ≠ y → G.Adj x y :=
    fun _ _ => h.outside_clique hG hn hI hsingle
  have hsingle' (x : O) : ∃! y : I, G.Adj x.val y.val := by
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp (hsingle x.val x.property)
    have hm : a ∈ neighborsIn G I x.val := ha.symm ▸ Set.mem_singleton a
    refine ⟨⟨a, hm.1⟩, hm.2, fun y hy => Subtype.ext ?_⟩
    exact Set.mem_singleton_iff.mp (ha ▸
      (show y.val ∈ neighborsIn G I x.val from ⟨y.property, hy⟩))
  let f : O → I := fun x => (hsingle' x).choose
  have hf (x : O) (y : I) : G.Adj x.val y.val ↔ f x = y :=
    ⟨fun hadj => ((hsingle' x).choose_spec.2 y hadj).symm,
     fun he => he ▸ (hsingle' x).choose_spec.1⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hset (z : O) : neighborsIn G I z.val = { (f z).val } := by
      ext t
      constructor
      · intro ht
        exact Set.mem_singleton_iff.mpr
          (congrArg Subtype.val ((hf z ⟨t,ht.1⟩).mp ht.2)).symm
      · intro ht
        have ht' : t = (f z).val := Set.mem_singleton_iff.mp ht
        subst t
        exact ⟨(f z).property, (hf z (f z)).mpr rfl⟩
    apply Subtype.ext
    exact h.outside_unique hI hsize hclique x.property y.property (hset x) (hxy.symm ▸ hset y)
  have hiCard : 2 ≤ I.ncard := by rw [h.one I hI]; omega
  have hf_surj : Function.Surjective f := by
    intro a
    obtain ⟨x, hx, ha⟩ := exists_neighborIn hG hI.1 hiCard a
    exact ⟨⟨x,hx⟩, (hf ⟨x,hx⟩ a).mp ha.2⟩
  letI : Fintype I := Fintype.ofFinite I
  have hcard : Fintype.card I = n := by rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card', h.one I hI]
  let eI : I ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let eO : O ≃ Fin n := (Equiv.ofBijective f ⟨hf_inj,hf_surj⟩).trans eI
  let e : Fin n ⊕ Fin n ≃ V :=
    (Equiv.sumCongr eO.symm eI.symm).trans (Equiv.sumComm O I |>.trans (Equiv.Set.sumCompl I))
  have hcore (i j : Fin n) :
      G.Adj (eO.symm i).val (eO.symm j).val ↔ i ≠ j := by
    constructor
    · intro hadj heq
      subst j
      exact G.irrefl hadj
    · intro hij
      apply hclique (eO.symm i).property (eO.symm j).property
      exact fun he => hij (eO.symm.injective (Subtype.ext he))
  have hleaf (i j : Fin n) :
      G.Adj (eI.symm i).val (eI.symm j).val ↔ False := by
    constructor
    · intro hadj
      exact hI.1 (eI.symm i).property (eI.symm j).property hadj.ne hadj
    · exact False.elim
  have hcross (i j : Fin n) :
      G.Adj (eO.symm i).val (eI.symm j).val ↔ i = j := by
    rw [hf, ← eI.apply_eq_iff_eq, eI.apply_symm_apply]
    change eO (eO.symm i) = j ↔ i = j
    rw [Equiv.apply_symm_apply]
  have hiso : WellHuedCorona.completeCorona n ≃g G := by
    refine ⟨e, ?_⟩
    rintro (i | i) (j | j)
    · exact hcore i j
    · exact hcross i j
    · exact ⟨fun hh => (hcross j i).mp hh.symm, fun hh => ((hcross j i).mpr hh).symm⟩
    · exact hleaf i j
  exact ⟨hiso.symm⟩

end WellHued
