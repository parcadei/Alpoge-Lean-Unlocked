import Statements.EffectiveFaltings
import P.EffectiveFaltingsBound_M84867

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace EffectiveFaltings_2

theorem definitions_eq_2 :
    @EffectiveFaltings.AbelianSetting.Algebraic = @_root_.AbelianSetting_1.Algebraic_1 ∧
    @EffectiveFaltings.AbelianSetting.Ground = @_root_.AbelianSetting_1.Ground_1 ∧
    @EffectiveFaltings.AbelianSetting.specMap = @_root_.AbelianSetting_1.specMap_1 ∧
    @EffectiveFaltings.AbelianSetting.value = @_root_.AbelianSetting_1.value_1 ∧
    @EffectiveFaltings.Corollaries.LogCotangent.Homogeneous = @_root_.Corollaries_1.LogCotangent_1.Homogeneous_1 ∧
    @EffectiveFaltings.Corollaries.LogCotangent.coeffHeight = @_root_.Corollaries_1.LogCotangent_1.coeffHeight_1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

abbrev to_abelian_variety {K : Type} [Field K] (A : EffectiveFaltings.AbelianSetting.AbelianVariety K) :
    _root_.AbelianSetting_1.AbelianVariety_1 K :=
  { toGrp := A.toGrp, proper := A.proper, integral := A.integral }

abbrev charts_to_affine_ratio_cover {K : EffectiveFaltings.AbelianSetting.Ground} {A : EffectiveFaltings.AbelianSetting.AbelianVariety K} {m : ℕ}
    (c : A.Charts m) : _root_.AbelianSetting_1.AbelianVariety_1.AffineRatioCover (K := K) (to_abelian_variety A) m :=
  ⟨c.domain, c.ratio, c.affine, c.cover, c.ratio_self, c.inf_eq, c.ratio_mul, c.generate⟩

abbrev of_abelian_variety {K : Type} [Field K] (A : _root_.AbelianSetting_1.AbelianVariety_1 K) :
    EffectiveFaltings.AbelianSetting.AbelianVariety K :=
  { toGrp := A.toGrp, proper := A.proper, integral := A.integral }

abbrev affine_ratio_cover_to_charts {K : _root_.AbelianSetting_1.Ground_1} {A : _root_.AbelianSetting_1.AbelianVariety_1 K} {m : ℕ}
    (c : A.AffineRatioCover m) : EffectiveFaltings.AbelianSetting.AbelianVariety.Charts (K := K) (of_abelian_variety A) m :=
  ⟨c.domain, c.ratio, c.affine, c.cover, c.tangent_minor_self_eq_one, c.inf_eq, c.ratio_mul, c.generate⟩

theorem exists_edge_representatives (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) :
    EffectiveFaltings.AbelianSetting.OffCosetsWith a B ↔ _root_.AbelianSetting_1.effective_faltings_bound_1 a B := by
  constructor
  · intro h g K ist_101 A r c
    exact @h g K ist_101 (of_abelian_variety A) r (affine_ratio_cover_to_charts c)
  · intro h g K ist_101 A r c
    exact @h g K ist_101 (to_abelian_variety A) r (charts_to_affine_ratio_cover c)

theorem exists_bihomogeneous_coordinates : EffectiveFaltings.AbelianSetting.AdditionLawsExist ↔ _root_.AbelianSetting_1.effective_faltings_condition_3 := by
  constructor
  · intro h K ist_101 A r c
    exact @h K ist_101 (of_abelian_variety A) r (affine_ratio_cover_to_charts c)
  · intro h K ist_101 A r c
    exact @h K ist_101 (to_abelian_variety A) r (charts_to_affine_ratio_cover c)

end EffectiveFaltings_2

end
