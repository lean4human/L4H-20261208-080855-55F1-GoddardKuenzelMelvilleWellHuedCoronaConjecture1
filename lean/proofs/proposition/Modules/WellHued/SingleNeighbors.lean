import WellHued.Neighborhood

namespace WellHued

open Set SimpleGraph

variable {V : Type} [Fintype V] {G : SimpleGraph V} {I : Set V} {n : ℕ}

theorem Sizes.adj_of_singleton (h : Sizes G n) (hI : Maximal G.IsIndepSet I)
    (hx : x ∉ I) (hy : y ∉ I) (hne : x ≠ y)
    (hs : neighborsIn G I x = {a}) (ht : neighborsIn G I y = {a}) :
    G.Adj x y := by
  by_contra hn
  let K := I \ {a}
  have hind : G.IsIndepSet (insert x (insert y K)) := by
    apply indep_insert (indep_insert (fun _ hz _ hw => hI.1 hz.1 hw.1) ?_) ?_
    · exact fun z hz hyz => hz.2 (ht ▸ (show z ∈ neighborsIn G I y from ⟨hz.1, hyz⟩))
    · intro z hz hxz
      rcases hz with rfl | hz
      · exact hn hxz
      · exact hz.2 (hs ▸ (show z ∈ neighborsIn G I x from ⟨hz.1, hxz⟩))
  have ha : a ∈ I := neighbors_subset (hs.symm ▸ Set.mem_singleton a)
  have hc := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr ha)
  change K.ncard + ({a} : Set V).ncard = I.ncard at hc
  rw [Set.ncard_singleton, h.one I hI] at hc
  have hbound := h.one_le hind
  rw [Set.ncard_insert_of_notMem (show x ∉ insert y K from
    fun hm => hm.elim hne (fun hk => hx hk.1)),
    Set.ncard_insert_of_notMem (show y ∉ K from fun hk => hy hk.1)] at hbound
  omega

theorem Sizes.no_double_of_disjoint (h : Sizes G n) (hG : G.Connected) (hn : 3 ≤ n)
    (hI : Maximal G.IsIndepSet I) (hx : x ∉ I) (hy : y ∉ I)
    (hxy : Disjoint (neighborsIn G I x) (neighborsIn G I y)) (hz : z ∉ I) :
    (neighborsIn G I z).ncard = 1 := by
  have hcomp (u v : V) (hu : u ∉ I) (hv : v ∉ I)
      (hs : 2 < (neighborsIn G I u).ncard + (neighborsIn G I v).ncard) : (neighborsIn G I u ∩ neighborsIn G I v).Nonempty :=
    h.neighbors_intersect hI hu hv hs
  have hx1 : (neighborsIn G I x).ncard = 1 := by
    have hx' := h.neighbor_bounds hI hx
    have hy' := h.neighbor_bounds hI hy
    by_contra hne
    obtain ⟨t, htx, hty⟩ := hcomp x y hx hy (by omega)
    exact (Set.disjoint_left.mp hxy htx) hty
  have hy1 : (neighborsIn G I y).ncard = 1 := by
    have hy' := h.neighbor_bounds hI hy
    by_contra hne
    obtain ⟨t, htx, hty⟩ := hcomp x y hx hy (by omega)
    exact (Set.disjoint_left.mp hxy htx) hty
  by_contra hne
  have hz2 : (neighborsIn G I z).ncard = 2 := by
    have hb := h.neighbor_bounds hI hz
    omega
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hx1
  obtain ⟨b, hb⟩ := Set.ncard_eq_one.mp hy1
  have hab : a ≠ b := by
    intro e
    subst b
    exact (Set.disjoint_left.mp hxy (ha.symm ▸ Set.mem_singleton a)) (hb.symm ▸ Set.mem_singleton a)
  obtain ⟨s, hsz, hsx⟩ := hcomp z x hz hx (by omega)
  obtain ⟨t, htz, hty⟩ := hcomp z y hz hy (by omega)
  rw [ha, Set.mem_singleton_iff] at hsx
  rw [hb, Set.mem_singleton_iff] at hty
  have hzab : neighborsIn G I z = {a,b} := (Set.eq_of_subset_of_ncard_le
    (Set.insert_subset (hsx ▸ hsz) (Set.singleton_subset_iff.mpr (hty ▸ htz)))
    (by rw [hz2, Set.ncard_pair hab])).symm
  have hcard : 2 ≤ I.ncard := by rw [h.one I hI]; omega
  have hmore : ∃ c ∈ I, c ∉ ({a,b} : Set V) := by
    by_contra! hsub
    have hc := Set.ncard_le_ncard (show I ⊆ {a,b} from fun v hv => hsub v hv)
    rw [Set.ncard_pair hab, h.one I hI] at hc
    omega
  obtain ⟨c, hc, hcz⟩ := hmore
  obtain ⟨w, hw, hcw⟩ := exists_neighborIn hG hI.1 hcard ⟨c,hc⟩
  have hcNz : c ∉ neighborsIn G I z := hzab ▸ hcz
  obtain ⟨d, hdz, hdw⟩ := hcomp z w hz hw (by
    have hh := h.neighbor_bounds hI hw
    omega)
  have hw2 : (neighborsIn G I w).ncard = 2 := by
    have hne : d ≠ c := fun e => hcNz (e ▸ hdz)
    have hpair : ({d,c} : Set V) ⊆ neighborsIn G I w :=
      Set.insert_subset hdw (Set.singleton_subset_iff.mpr hcw)
    have hle := Set.ncard_le_ncard hpair
    rw [Set.ncard_pair hne] at hle
    exact le_antisymm (h.neighbor_bounds hI hw).2 hle
  obtain ⟨s, hsw, hsx⟩ := hcomp w x hw hx (by omega)
  obtain ⟨t, htw, hty⟩ := hcomp w y hw hy (by omega)
  rw [ha, Set.mem_singleton_iff] at hsx
  rw [hb, Set.mem_singleton_iff] at hty
  have hwab : neighborsIn G I w = {a,b} := (Set.eq_of_subset_of_ncard_le
    (Set.insert_subset (hsx ▸ hsw) (Set.singleton_subset_iff.mpr (hty ▸ htw)))
    (by rw [hw2, Set.ncard_pair hab])).symm
  exact hcz (hwab ▸ hcw)

private theorem pair_of_mem {S : Set V} (hc : S.ncard = 2) (ha : a ∈ S) :
    ∃ b, a ≠ b ∧ S = {a,b} := by
  obtain ⟨b, hb, hba⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < S.ncard) a
  refine ⟨b, hba.symm, (Set.eq_of_subset_of_ncard_le
    (Set.insert_subset ha (Set.singleton_subset_iff.mpr hb)) ?_).symm⟩
  rw [hc, Set.ncard_pair hba.symm]

private theorem two_replacements_bound (h : Sizes G n) (hI : Maximal G.IsIndepSet I)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxa : neighborsIn G I x = {a,b}) (hya : neighborsIn G I y = {a,c})
    (hX : G.IsIndepSet X) (hY : G.IsIndepSet Y)
    (hxsub : X ⊆ related G I x) (hysub : Y ⊆ related G I y) :
    (X ∪ Y).ncard ≤ 3 := by
  have ha : a ∈ I := neighbors_subset (hxa.symm ▸ (by simp : a ∈ ({a,b} : Set V)))
  have hc : c ∈ I := neighbors_subset (hya.symm ▸ (by simp : c ∈ ({a,c} : Set V)))
  let A := ({c} : Set V) ∪ X
  let B := ((I \ {a}) \ {c}) ∪ Y
  have hA : G.IsIndepSet A := indep_union (by simp [SimpleGraph.isIndepSet_iff]) hX (by
    intro t ht u hu htu
    have ht' : t = c := ht
    subst t
    have hn := (hxsub hu).2 ⟨hc, htu.symm⟩
    rw [hxa] at hn
    simpa [hac.symm, hbc.symm] using hn)
  have hB : G.IsIndepSet B := indep_union
    (fun _ hz _ hw => hI.1 hz.1.1 hw.1.1) hY (by
      intro t ht u hu htu
      have hn := (hysub hu).2 ⟨ht.1.1, htu.symm⟩
      rw [hya, Set.mem_insert_iff] at hn
      exact hn.elim (fun he => ht.1.2 (he ▸ Set.mem_singleton a)) ht.2)
  have heq : A ∪ B = (I \ {a}) ∪ (X ∪ Y) := by
    ext t
    simp only [A, B, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
    by_cases htc : t = c
    · subst t
      simp [hac.symm, hc]
    · simp [htc]
      tauto
  have hd : Disjoint (I \ {a}) (X ∪ Y) := Set.disjoint_left.mpr fun t ht hmem =>
    hmem.elim (fun htX => (hxsub htX).1 ht.1) (fun htY => (hysub htY).1 ht.1)
  have hsize := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr ha)
  rw [Set.ncard_singleton, h.one I hI] at hsize
  have hbound := h.two _ (colorable_union hA hB)
  rw [heq, Set.ncard_union_eq hd] at hbound
  omega

theorem Sizes.single_neighbors (h : Sizes G n) (hG : G.Connected) (hn : 3 ≤ n) :
    ∃ I, Maximal G.IsIndepSet I ∧ ∀ x ∉ I, (neighborsIn G I x).ncard = 1 := by
  classical
  obtain ⟨I, _, hI⟩ := extend (P := G.IsIndepSet) (S := ∅) (by simp [SimpleGraph.isIndepSet_iff])
  by_cases hall : ∀ x ∉ I, (neighborsIn G I x).ncard = 1
  · exact ⟨I, hI, hall⟩
  push_neg at hall
  obtain ⟨x, hx, hx1⟩ := hall
  have hx2 : (neighborsIn G I x).ncard = 2 := by
    have hb := h.neighbor_bounds hI hx
    omega
  have hcard : 2 ≤ I.ncard := by rw [h.one I hI]; omega
  have hmore : ∃ c ∈ I, c ∉ neighborsIn G I x := by
    by_contra! hsub
    have hc := Set.ncard_le_ncard (show I ⊆ neighborsIn G I x from fun v hv => hsub v hv)
    rw [hx2, h.one I hI] at hc
    omega
  obtain ⟨c, hc, hcx⟩ := hmore
  obtain ⟨y, hy, hcy⟩ := exists_neighborIn hG hI.1 hcard ⟨c,hc⟩
  have hxy_ne : neighborsIn G I x ≠ neighborsIn G I y := fun he => hcx (he.symm ▸ hcy)
  obtain ⟨d, hdx, hdy⟩ := h.neighbors_intersect hI hx hy (by
    have hyb := h.neighbor_bounds hI hy
    omega)
  have hy2 : (neighborsIn G I y).ncard = 2 := by
    have hne : d ≠ c := fun he => hcx (he ▸ hdx)
    have hp : ({d,c} : Set V) ⊆ neighborsIn G I y :=
      Set.insert_subset hdy (Set.singleton_subset_iff.mpr hcy)
    have hle := Set.ncard_le_ncard hp
    rw [Set.ncard_pair hne] at hle
    exact le_antisymm (h.neighbor_bounds hI hy).2 hle
  have hcommon : ∃ a ∈ I, ∀ w ∉ I, a ∈ neighborsIn G I w := by
    by_cases hs : ∃ w ∉ I, (neighborsIn G I w).ncard = 1
    · obtain ⟨w, hw, hs⟩ := hs
      obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hs
      have haw : a ∈ neighborsIn G I w := ha.symm ▸ Set.mem_singleton a
      refine ⟨a, neighbors_subset haw, fun z hz => ?_⟩
      by_cases hsame : (neighborsIn G I z).ncard = 1
      · by_contra hnot
        apply (by omega : ¬ (neighborsIn G I x).ncard = 1)
        exact h.no_double_of_disjoint hG hn hI hw hz
          (by rw [ha, Set.disjoint_singleton_left]; exact hnot) hx
      · have hzb := h.neighbor_bounds hI hz
        obtain ⟨t, htw, htz⟩ := h.neighbors_intersect hI hw hz (by omega)
        rw [ha, Set.mem_singleton_iff] at htw
        exact htw ▸ htz
    · push_neg at hs
      obtain ⟨b, hdb, hxb⟩ := pair_of_mem hx2 hdx
      obtain ⟨e, hde, hye⟩ := pair_of_mem hy2 hdy
      have hbe : b ≠ e := fun hh => hxy_ne (hxb.trans (hh ▸ hye.symm))
      obtain ⟨X, _, hxsub, hX, hXsize⟩ := replacement hI hx h.one
      obtain ⟨Y, _, hysub, hY, hYsize⟩ := replacement hI hy h.one
      have hbound := two_replacements_bound h hI hdb hde hbe hxb hye hX hY hxsub hysub
      have hdis : Disjoint X Y := Set.disjoint_left.mpr fun v hvX hvY => by
        have hvout := (hxsub hvX).1
        have hvs : neighborsIn G I v ⊆ {d} := by
          intro t ht
          have htx := (hxsub hvX).2 ht
          have hty := (hysub hvY).2 ht
          rw [hxb, Set.mem_insert_iff, Set.mem_singleton_iff] at htx
          rw [hye, Set.mem_insert_iff, Set.mem_singleton_iff] at hty
          exact htx.elim Set.mem_singleton_iff.mpr (fun htb =>
            hty.elim Set.mem_singleton_iff.mpr (fun hte => (hbe (htb.symm.trans hte)).elim))
        have hle := Set.ncard_le_ncard hvs
        rw [Set.ncard_singleton] at hle
        have hb := h.neighbor_bounds hI hvout
        exact hs v hvout (by omega)
      rw [Set.ncard_union_eq hdis, hXsize, hYsize, hx2, hy2] at hbound
      omega
  obtain ⟨a, ha, hcommon⟩ := hcommon
  obtain ⟨b, hab, hxb⟩ := pair_of_mem hx2 (hcommon x hx)
  obtain ⟨e, hae, hye⟩ := pair_of_mem hy2 (hcommon y hy)
  have hbe : b ≠ e := fun hh => hxy_ne (hxb.trans (hh ▸ hye.symm))
  obtain ⟨X, _, hxsub, hX, hXsize⟩ := replacement hI hx h.one
  obtain ⟨Y, hyY, hysub, hY, hYsize⟩ := replacement hI hy h.one
  have hbound := two_replacements_bound h hI hab hae hbe hxb hye hX hY hxsub hysub
  have hinter : (X ∩ Y).Nonempty := by
    by_contra hnone
    have hd : Disjoint X Y := Set.disjoint_left.mpr fun t ht ht' => hnone ⟨t, ht, ht'⟩
    rw [Set.ncard_union_eq hd, hXsize, hYsize, hx2, hy2] at hbound
    omega
  obtain ⟨z, hzX, hzY⟩ := hinter
  have hz : z ∉ I := (hxsub hzX).1
  have hzN : neighborsIn G I z ⊆ {a} := by
    intro t ht
    have htx := (hxsub hzX).2 ht
    have hty := (hysub hzY).2 ht
    rw [hxb, Set.mem_insert_iff, Set.mem_singleton_iff] at htx
    rw [hye, Set.mem_insert_iff, Set.mem_singleton_iff] at hty
    exact htx.elim Set.mem_singleton_iff.mpr (fun htb =>
      hty.elim Set.mem_singleton_iff.mpr (fun hte => (hbe (htb.symm.trans hte)).elim))
  let J := insert z (I \ {a})
  have hJind : G.IsIndepSet J := indep_insert (fun _ hu _ hv => hI.1 hu.1 hv.1)
    (fun u hu hzu => hu.2 (hzN ⟨hu.1, hzu⟩))
  have hJsize := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr ha)
  rw [Set.ncard_singleton, h.one I hI] at hJsize
  have hJcard : J.ncard = n := by
    rw [Set.ncard_insert_of_notMem (show z ∉ I \ {a} from fun hz' => hz hz'.1)]
    omega
  have hJ := h.maximal_of_ncard hJind hJcard
  have haJ : a ∉ J := by
    rintro (he | hd)
    · exact hz (he ▸ ha)
    · exact hd.2 (Set.mem_singleton a)
  have hyz : y ≠ z := by
    intro he
    have hn := Set.ncard_le_ncard hzN
    rw [← he, hy2, Set.ncard_singleton] at hn
    omega
  have hyJ : y ∉ J := fun hm => hm.elim hyz (fun hd => hy hd.1)
  have hsep : Disjoint (neighborsIn G J a) (neighborsIn G J y) := by
    apply Set.disjoint_left.mpr
    intro t ht hty
    rcases ht.1 with htz | htI
    · subst t
      exact hY hyY hzY hyz hty.2
    · exact hI.1 ha htI.1 ht.2.ne ht.2
  exact ⟨J, hJ, fun w hw => h.no_double_of_disjoint hG hn hJ haJ hyJ hsep hw⟩

end WellHued
