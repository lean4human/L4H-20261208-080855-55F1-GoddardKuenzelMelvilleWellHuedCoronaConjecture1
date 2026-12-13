import Target
import WellHued.Independent

namespace WellHued

open Set SimpleGraph WellHuedCorona

variable {n k : ℕ} {S : Set (Fin n ⊕ Fin n)}

private theorem corona_card (S : Set (Fin n ⊕ Fin n)) :
    S.ncard = (Sum.inl ⁻¹' S).ncard + (Sum.inr ⁻¹' S).ncard := by
  have h : S = Sum.inl '' (Sum.inl ⁻¹' S) ∪ Sum.inr '' (Sum.inr ⁻¹' S) := by
    ext x
    cases x <;> simp
  conv_lhs => rw [h]
  rw [Set.ncard_union_eq Set.disjoint_image_inl_image_inr,
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]

private theorem corona_one
    (h : Maximal (fun T : Set (Fin n ⊕ Fin n) => ((completeCorona n).induce T).Colorable 1) S) :
    S.ncard = n := by
  have hI : Maximal (completeCorona n).IsIndepSet S :=
    ⟨colorable_one_iff.mp h.1, fun _ hT => h.2 (colorable_one_iff.mpr hT)⟩
  obtain ⟨hindep, hdom⟩ := maximal_iff_domination.mp hI
  let A : Set (Fin n) := Sum.inl ⁻¹' S
  let B : Set (Fin n) := Sum.inr ⁻¹' S
  have hdisj : Disjoint A B := by
    refine Set.disjoint_left.mpr (fun {i} hi hj => ?_)
    exact hindep (show Sum.inl i ∈ S from hi) (show Sum.inr i ∈ S from hj)
      Sum.inl_ne_inr (show (completeCorona n).Adj (Sum.inl i) (Sum.inr i) from rfl)
  have hcov : A ∪ B = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr (fun i => ?_)
    by_cases hi : Sum.inr i ∈ S
    · exact Or.inr hi
    · obtain ⟨y, hy, hyi⟩ := hdom (Sum.inr i) hi
      cases y with
      | inl j =>
        change j = i at hyi
        subst j
        exact Or.inl hy
      | inr j => exact False.elim hyi
  rw [corona_card, ← Set.ncard_union_eq hdisj, hcov, Set.ncard_univ, Nat.card_fin]

private theorem corona_colorable_iff (hk : 2 ≤ k) :
    ((completeCorona n).induce S).Colorable k ↔ (Sum.inl ⁻¹' S).ncard ≤ k := by
  classical
  let A : Set (Fin n) := Sum.inl ⁻¹' S
  have hcard : Fintype.card A = A.ncard := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  constructor
  · rintro ⟨c⟩
    let f : A → Fin k := fun i => c ⟨Sum.inl i.val, i.property⟩
    have hinj : Function.Injective f := by
      intro i j heq
      by_contra hne
      have hij : i.val ≠ j.val := fun hh => hne (Subtype.ext hh)
      exact (c.valid (show ((completeCorona n).induce S).Adj
        ⟨Sum.inl i.val, i.property⟩ ⟨Sum.inl j.val, j.property⟩ from hij)) heq
    simpa [hcard] using Fintype.card_le_of_injective f hinj
  · intro h
    obtain ⟨e⟩ : Nonempty (A ↪ Fin k) :=
      Function.Embedding.nonempty_of_card_le (by simpa [hcard] using h)
    let zero : Fin k := ⟨0, by omega⟩
    let one : Fin k := ⟨1, by omega⟩
    have hne : one ≠ zero := by
      intro heq
      have hval := congrArg Fin.val heq
      change 1 = 0 at hval
      omega
    let leafColor (i : Fin n) : Fin k :=
      if hi : i ∈ A then (if e ⟨i, hi⟩ = zero then one else zero) else zero
    have hleaf (i : A) : e i ≠ leafColor i.val := by
      intro heq
      simp only [leafColor, dite_eq_left i.property] at heq
      by_cases hzero : e i = zero
      · rw [ite_eq_left hzero, hzero] at heq
        exact hne heq.symm
      · exact hzero (heq.trans (ite_eq_right hzero))
    let color : S → Fin k := fun ⟨v, hv⟩ =>
      match v with
      | .inl i => e ⟨i, hv⟩
      | .inr i => leafColor i
    refine ⟨Coloring.mk color ?_⟩
    rintro ⟨i | i, hi⟩ ⟨j | j, hj⟩ hadj
    · change i ≠ j at hadj
      exact fun heq => hadj (congrArg Subtype.val (e.injective heq))
    · change i = j at hadj
      subst j
      exact hleaf ⟨i, hi⟩
    · change j = i at hadj
      subst j
      exact (hleaf ⟨i, hj⟩).symm
    · exact False.elim hadj

private theorem corona_many (hk : 2 ≤ k)
    (h : Maximal (fun T : Set (Fin n ⊕ Fin n) => ((completeCorona n).induce T).Colorable k) S) :
    S.ncard = n + min k n := by
  classical
  let A : Set (Fin n) := Sum.inl ⁻¹' S
  let B : Set (Fin n) := Sum.inr ⁻¹' S
  have hA : A.ncard ≤ k := (corona_colorable_iff hk).mp h.1
  have hB : B = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr (fun i => ?_)
    have heq : Sum.inl ⁻¹' (insert (Sum.inr i) S) = A := by
      ext j
      simp [A]
    have hplus := (corona_colorable_iff hk).mpr (heq.symm ▸ hA)
    exact h.2 hplus (Set.subset_insert _ _) (Set.mem_insert _ _)
  have hfin : (Set.univ : Set (Fin n)).ncard = n := by
    rw [Set.ncard_univ, Nat.card_fin]
  have hAn : A.ncard ≤ n := by
    exact (Set.ncard_le_ncard (Set.subset_univ A)).trans_eq hfin
  have hAeq : A.ncard = min k n := by
    apply le_antisymm (le_min hA hAn)
    by_contra! hlt
    obtain ⟨i, -, hi⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
      (show A.ncard < (Set.univ : Set (Fin n)).ncard by rw [hfin]; omega)
    have heq : Sum.inl ⁻¹' (insert (Sum.inl i) S) = insert i A := by
      ext j
      simp [A]
    have hnew : (Sum.inl ⁻¹' (insert (Sum.inl i) S)).ncard ≤ k := by
      rw [heq, Set.ncard_insert_of_notMem hi]
      omega
    exact hi (h.2 ((corona_colorable_iff hk).mpr hnew)
      (Set.subset_insert _ _) (Set.mem_insert _ _))
  change S.ncard = n + min k n
  rw [corona_card]
  change A.ncard + B.ncard = _
  rw [hAeq, hB, hfin, Nat.add_comm]

private theorem corona_connected (hn : 0 < n) : (completeCorona n).Connected := by
  let : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, hn⟩⟩
  have hc (i j : Fin n) : (completeCorona n).Reachable (Sum.inl i) (Sum.inl j) := by
    by_cases hij : i = j
    · subst j
      exact Reachable.rfl
    · exact Adj.reachable (show (completeCorona n).Adj (Sum.inl i) (Sum.inl j) from hij)
  have hl (i : Fin n) : (completeCorona n).Reachable (Sum.inl i) (Sum.inr i) :=
    Adj.reachable (show (completeCorona n).Adj (Sum.inl i) (Sum.inr i) from rfl)
  refine ⟨?_⟩
  rintro (i | i) (j | j)
  · exact hc i j
  · exact (hc i j).trans (hl j)
  · exact (hl i).symm.trans (hc i j)
  · exact (hl i).symm.trans ((hc i j).trans (hl j))

private theorem maximal_colorable_image {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {S : Set V}
    (h : Maximal (fun T => (G.induce T).Colorable k) S) :
    Maximal (fun T => (H.induce T).Colorable k) (e '' S) := by
  have eS := e.induce (e.toEquiv.bijOn_image (s := S))
  refine ⟨h.1.of_hom eS.symm.toHom, fun T hT hST y hy => ?_⟩
  let U := e ⁻¹' T
  have eU : G.induce U ≃g H.induce T := e.induce (by
    refine ⟨fun _ hx => hx, e.injective.injOn, ?_⟩
    intro y hy
    exact ⟨e.symm y, by simpa [U] using hy, e.apply_symm_apply y⟩)
  have hSU : S ⊆ U := fun x hx => hST ⟨x, hx, rfl⟩
  have hmem : e.symm y ∈ U := by
    change e (e.symm y) ∈ T
    simpa using hy
  exact ⟨e.symm y, h.2 (hT.of_hom eU.toHom) hSU hmem, e.apply_symm_apply y⟩

theorem corona_has_sequence {V : Type} {G : SimpleGraph V} (hn : 4 ≤ n)
    (e : G ≃g completeCorona n) :
    G.Connected ∧ ∃ a : ℕ → ℕ, HasSequence G a ∧ a 1 = n ∧ a 2 = a 1 + 2 := by
  let a : ℕ → ℕ := fun k => if k = 1 then n else n + min k n
  refine ⟨e.connected_iff.mpr (corona_connected (by omega)), a, ?_, by simp [a], ?_⟩
  · intro k hk S hS
    have hcard := Set.ncard_image_of_injective S e.injective
    rw [← hcard]
    have himg := maximal_colorable_image e hS
    by_cases heq : k = 1
    · subst k
      simpa [a] using corona_one himg
    · simpa [a, heq] using corona_many (by omega) himg
  · simp [a, min_eq_left (show 2 ≤ n by omega)]

end WellHued
