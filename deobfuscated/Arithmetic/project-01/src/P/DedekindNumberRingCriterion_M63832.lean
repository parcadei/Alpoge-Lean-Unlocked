module
public import P.WittCoordinateRelations_M53833
public import P.TwoSidedPhaseProductIdentity_M02237
public import P.IsTranscendenceBasisOfIndependent_M04617
public import P.NumberRingFactorizationHolds_M91086
public import P.RegularOnSmul_M93059

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
open Dual
open scoped NNReal ENNReal
open NumberField IsDedekindDomain Neron_1 number_ring_condition_3 Module
open scoped nonZeroDivisors

public theorem dedekind_number_ring_criterion : ring_equation_condition := by
  rintro K₀ g L K _ _ _ _ m _ H is_unit_of_invertible_change ⟨c₀, hc₀, ne⟩ sub ⟨I, I₀, rfl, le⟩
  let 𝔟 : Submodule (𝓞 L) L :=
    { carrier := smoothMultipliers_1 L (𝓞 L) (m.base_change_volume_form L K)
      zero_mem' := fun O _ _ => by rw [map_zero, zero_smul]; exact dedekind_ideal_estimate.regular_on_zero _
      add_mem' := fun ha hb O h k => by rw [map_add, add_smul]; exact dedekind_ideal_estimate.regular_on_add (ha O h k) (hb O h k)
      smul_mem' := fun r c hc O h k => by
        rw [Algebra.smul_def, map_mul, mul_smul]
        exact dedekind_ideal_estimate.regular_on_smul (fun _ hx _ hy => O.mul_mem hx hy) (k r) (hc O h k) }
  let J : FractionalIdeal (𝓞 L)⁰ L := ⟨𝔟, FractionalIdeal.isFractional_of_le sub⟩
  have J₀ : J ≠ 0 := fun q => ne (FractionalIdeal.eq_zero_iff.1 q c₀ hc₀)
  have basis := ((K₀.dual_additive_lattice_condition L K g).1 m).1
  obtain ⟨L₁, _, _, a, h⟩ := K₀.dual_number_field_condition g L K m I 1 I₀ one_pos is_unit_of_invertible_change ⟨L, _, ‹_›, RingHom.id L, by
    intro L' K' _ _ _ _ _ b hb j hj w' c hc
    obtain rfl : j = b := RingHom.ext fun x => (algebraMap L' K').injective (RingHom.congr_fun (hj.trans hb.1) x)
    let _ := j.toAlgebra
    obtain ⟨a'⟩ : Nonempty (L' →+* base_field) := ⟨(IsAlgClosed.lift : L' →ₐ[ℚ] base_field)⟩
    obtain ⟨s, hs'⟩ := (K₀.dual_extends_number_field_embedding L' a').1 w'
    obtain ⟨w, hs⟩ := (K₀.dual_extends_number_field_embedding L (a'.comp j)).2.1 s
    obtain ⟨O, cont_diff_at_smul_fderiv_apply, norm_bound_operator_action, etale_solution_iff⟩ := number_field_prime_condition_holds_2 L K g _ J J₀ rfl w
    obtain ⟨T, hT⟩ := dedekind_field_condition_holds_14 L K g w O _ m.isTranscendenceBasis cont_diff_at_smul_fderiv_apply norm_bound_operator_action
    obtain ⟨O', hT', up⟩ := number_ring_factorization_holds L K g w O T hT L' K' w' hb (valuation_power_bound_1.height_one_place_compatibility rfl hs hs')
    obtain ⟨f, hf⟩ := valuation_power_bound_1.exists_gram_form_of_smooth_coordinates K₀.dual_intermediate_valuation_restriction hT (m.coeff : K) fun i => m.coord i
    have f₀ : f ≠ 0 := fun q => m.coeff_ne_zero (Subtype.ext (valuation_power_bound_1.gram_form_injective K₀.dual_intermediate_valuation_restriction basis.1
      (hf.trans (by simp [q, gram_form_eq_quadratic_of_sum]))))
    obtain ⟨e, e₀, h₁, h₂⟩ := height_one_ideal_bound L K w O cont_diff_at_smul_fderiv_apply norm_bound_operator_action f f₀
    have ord := etale_solution_iff e⁻¹ (inv_ne_zero e₀) ⟨1, fun _ => f / algebraMap L K e, fun _ => T, fun _ => ⟨h₁, hT.mem⟩, by
      rw [show m.base_change_volume_form L K = _ from hf, Fin.sum_univ_one, gram_form_eq_quadratic_of_sum, smul_smul, map_inv₀, inv_mul_eq_div]⟩
    obtain ⟨d, hd, d₀, sum_109⟩ := ideal_factorization_condition_7.exists_mem_order_le_count w J₀
    have int : algebraMap L K (d * e)⁻¹ ∈ O := (norm_bound_operator_action _).2 ((valuation_le_one_iff_of_lies_above w (inv_ne_zero (mul_ne_zero d₀ e₀))).2
      (by rw [place_order_inv_1] at ord ⊢; rw [place_order_mul_1 w d₀ e₀]; omega))
    have reg : algebraMap L' K' c * algebraMap K K' f ∈ O' := valuation_power_bound_1.regularity_in_smooth_coordinates K₀.dual_intermediate_valuation_restriction hT' (by
      have := hc O' hT'.smooth fun r => (hT'.above _).2 (w'.valuation_le_one r)
      rwa [show m.base_change_volume_form L' K' = _ from valuation_power_bound_1.base_change_of_compatible_maps K₀.dual_valued_subfield_condition j (algebraMap K K') hj.symm hf, gram_form_eq_quadratic_of_sum,
        smul_smul] at this)
    refine ⟨d, sub hd, ?_⟩
    rw [pow_one, ← div_le_one₀ (zero_lt_iff.2 (by simpa using d₀)), ← map_div₀, ← hT'.above]
    convert O'.mul_mem reg (up _ (O.mul_mem int h₂)) using 1
    have q : f * (algebraMap L K (d * e)⁻¹ * (algebraMap L K e / f)) = (algebraMap L K d)⁻¹ := by
      have : algebraMap L K e ≠ 0 := by simpa using e₀
      rw [map_inv₀, map_mul]
      field_simp
    rw [mul_assoc, ← map_mul, q, map_div₀, show algebraMap L' K' (j d) = _ from RingHom.congr_fun hj d, div_eq_mul_inv,
      RingHom.comp_apply, map_inv₀]⟩
  refine ⟨L₁, _, ‹_›, a, fun L' K' _ _ _ _ _ b hb => (h L' K' b hb).imp fun _ k => ⟨k.1, k.2.1, k.2.2.trans ?_⟩⟩
  rwa [Nat.cast_one, div_one, neg_div, add_div]

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39
