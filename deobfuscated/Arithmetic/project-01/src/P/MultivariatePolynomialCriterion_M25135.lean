module
public import P.DerivationMinorTerm_M40232
import P.FirstSymmEqFst_M03227
import P.ZeroEqMkZero_M64983
import P.PolynomialAtlas_M05564

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.valuation_growth_bound
open MvPolynomial valuation_level_condition

public theorem multivariate_polynomial_criterion_48 : exists_frobenius_derivation_on_etale_pair := by
  intro p _ σ S _ _ P x ξ
  have ring := polynomial_estimate_holds polynomial_atlas_1
  obtain ⟨V, _, first, second, hj, hb⟩ := ring p S 1
  choose v wed_100 using fun j => hb.2 (x (algebraMap (MvPolynomial σ ℤ) P.Ring (X j)), ξ j)
  let h := eval₂Hom (Int.castRingHom V) v
  have e : ∀ a, first (h a) = x.comp (algebraMap _ P.Ring) a := fun a => RingHom.congr_fun (f := first.comp h)
    (MvPolynomial.ringHom_ext (fun r => by simp) fun j => by simpa [h] using congrArg Prod.fst (wed_100 j)) a
  obtain ⟨δ, h₁, h₂⟩ := polynomial_interpolation_condition_holds ring p (MvPolynomial σ ℤ) P.Ring S x 1 (fun a => second (h a))
    ⟨fun a b => by rw [map_add, hj.map_add, e, e], fun a b => by rw [map_mul, hj.map_mul, e, e]⟩
  exact ⟨δ, h₁, fun j => by simpa [h, h₂] using congrArg Prod.snd (wed_100 j)⟩

end w_arith.AbelianHeights_1.GradedOperatorExpansion.valuation_growth_bound
