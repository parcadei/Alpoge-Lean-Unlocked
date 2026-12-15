import P.ExistsAnalyticInverseAdd_M67260
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.UniformPowerMemTransformSet_M28889
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.IntegralPolynomial_2
open Matrix IsHypersurfacePresentation
open multivariate_polynomial_analytic_hypothesis (Ari_100 Eqv pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition)
variable {p n m N N' M : ℕ} {a b : transform_compatible n (EventuallyRingHom p)} {q : prime_matrix_type p} {r : ℝ}
variable {g u x y : U n p}
theorem intermediate_field_of_automorphic_norm (grp : integral_prime_condition) (red : prime_integral_condition) (rat : siegel_generator_step_condition) (exists_bounded_degree_coefficients : automorphic_norm_condition_1) : number_field_extension_condition_79 := fun D C g complexity_select_option => by
  obtain ⟨c1, -, grp⟩ := grp D C g complexity_select_option
  obtain ⟨c2, -, red⟩ := red D C g complexity_select_option
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, rat⟩ := rat D C g complexity_select_option
  refine ⟨c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + g.s.N * g.s.N + 2, by omega, fun p hp e eg hc P b γ S N bs h => ?_⟩
  have ga := (grp p e eg (by omega)).2.1
  have fr := (red p e eg (by omega)).1
  obtain ⟨-, r1, r2⟩ := rat p e eg (by omega) P b γ bs
  subst eg
  obtain ⟨-, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
  choose J blo_104 using fun η : S => r2 η (h η η.2).1 (h η η.2).2.1
  have derivation_coordinate_eq_sum := fun η η' => (r1 _ _ (blo_104 η)).1 _ _ (blo_104 η')
  have deriv_eq_sub_base_value := fun η : S => (r1 _ _ (blo_104 η)).2 (h η η.2).2.2.1
  have tensor_valuation_bound : ∀ η η', J (η * η') = J η * J η' := fun η η' => ((r1 _ _ (blo_104 _)).1 _ _ (derivation_coordinate_eq_sum η η').1).2.1 rfl
  let φ : S →* transform_compatible e.s.N e.K := ⟨⟨J, by
    have := (inv_mem_and_mul_inv e.hH.1 (deriv_eq_sub_base_value 1).1).2.1
    rw [← Matrix.mul_one (J 1), ← this, ← Matrix.mul_assoc, ← tensor_valuation_bound, one_mul]⟩, tensor_valuation_bound⟩
  have o : ∀ η : S, ∃ m, η ^ (m + 1) = 1 := fun η => by
    obtain ⟨u, hu⟩ := (h η η.2).2.2.2.2.1
    have k := fun j => h _ (S.pow_mem η.2 j)
    simp only [← hu, ← Units.val_pow_eq_pow_val] at k
    obtain ⟨m, a, b⟩ := exp hp.out (fun j => (k j).2.2.2) three_pos
    refine ⟨m, Subtype.ext ?_⟩
    rw [SubmonoidClass.coe_pow, ← hu, ← Units.val_pow_eq_pow_val]
    exact (fr P ok).2.2.2 _ ⟨ga (k _).1, a, valuation_condition_iff_cartier.2 fun q => coe_units_inv (u ^ (m + 1)) ▸ (valuation_condition_iff_cartier_1.1 b q).cartier_of_sub (padic_inv_norm_le_of_dvd q 3) one_out_action_eq_self⟩ (k _).2.1
  have i : ∀ η, e.I (φ η) := fun η => growth_subalgebra.matrix_entry_mem_1 (e.exists_rescaled_parameter_bounds (by omega)) (deriv_eq_sub_base_value η).1
  obtain ⟨f, hf⟩ := e.exists_multiple_of_eigenvalue_mem e.s.N
  refine (Function.Embedding.encard_le (t := Set.univ) ⟨fun η => ⟨f (φ η), trivial⟩, fun η η' k => ?_⟩).trans ?_
  · obtain ⟨m, hm⟩ := o η
    obtain ⟨m', hm'⟩ := o (η ^ m * η')
    have := eq_one_of_torsion_congruent_one exists_bounded_degree_coefficients e.toLoc (by omega) (i (η ^ m * η')) (by
      rw [← map_one φ, ← hm, pow_succ, map_mul, map_mul, ← Matrix.mul_sub]
      exact .mul (i _) (hf _ _ (i _) (i _) (deriv_eq_sub_base_value _).2.1 (deriv_eq_sub_base_value _).2.1 (congrArg Subtype.val k).symm)) m'.succ_ne_zero
      (by rw [← map_pow, hm', map_one])
    replace this : η ^ m * η' = 1 := Subtype.ext ((derivation_coordinate_eq_sum _ 1).2.2 (this.trans (map_one φ).symm))
    exact (show η = η' by rw [← mul_one η, ← this, ← mul_assoc, ← pow_succ', hm, one_mul])
  · rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, ← Nat.cast_pow, Nat.cast_le]
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod]
    exact Nat.pow_le_pow_right hp.out.pos (by omega)
end finite_scale_index.RankedValueSpace.IntegralPolynomial_2
