import Target
import WellHued.Structure
import WellHued.Converse

theorem wishpool_solution : wishpool_target_prop := by
  intro V _ G n hn
  constructor
  · rintro ⟨hG, a, ha, ha₁, ha₂⟩
    have htwo (S) (hS : Maximal (fun T => (G.induce T).Colorable 2) S) :
        S.ncard = n + 2 := by
      rw [ha 2 (by decide) S hS, ha₂, ha₁]
    have hs : WellHued.Sizes G n := by
      refine ⟨fun I hI => (ha 1 (by decide) I (WellHued.maximal_one hI)).trans ha₁,
        fun S hS => WellHued.all_colorable_le htwo hS⟩
    exact hs.corona_iso hG (by omega) htwo
  · rintro ⟨e⟩
    exact WellHued.corona_has_sequence hn e
