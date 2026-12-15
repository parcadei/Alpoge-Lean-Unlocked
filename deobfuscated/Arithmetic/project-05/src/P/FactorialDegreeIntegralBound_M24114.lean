import P.EncardBoundedPolynomialPairsLe_M06581
import P.FiberCountRigidity_M19377

open ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle

open NumberField denominator_number_field_valuation_condition

theorem factorial_degree_integral_bound {β S : ℕ → ℕ} (s : ∀ n, frame_index_condition (β n) n (S n)) :
    uniform_polynomial_height_condition β (fun n => (field_degree_bound_1 (β n) (S n)).factorial) fun n k =>
      integrality_bound_1 (β n) n (S n) k := by
  intro K _ n A k R ζ hn hd scaled_ball_mean_le_integral ⟨d₂, good⟩ k₀ dvd root
  have d₁ := hd.trans (min_le_left _ _)
  have hK := And.intro (hd.trans (min_le_right _ _)) scaled_ball_mean_le_integral
  have : NeZero (extension_degree_bound (faltings_bound A) k) :=
    ⟨by unfold extension_degree_bound polynomial_level_bound; positivity⟩
  obtain ⟨e, he⟩ := primitive_root_iff_exists_embedding.1 root
  obtain ⟨F⟩ := ((residue_matrix_bound_1 K).2 A e).1
  obtain ⟨χ, hχ⟩ := (residue_matrix_bound_1 K).1
  obtain ⟨_, hE, inv⟩ := (s n).polarization_single_add_sub K A e _ F d₁ d₂ hK good χ hχ
  obtain ⟨Y, cover⟩ := F.uniform_bound_on_compact_flats hχ hE (Nat.factorial_ne_zero _) inv
  beta_reduce at dvd ⊢
  generalize (field_degree_bound_1 (β n) (S n)).factorial = q at *
  obtain ⟨j, hj⟩ : q ∣ k := ((dvd_mul_right _ _).mul_right _).trans dvd
  let X : SeparatingFormFamily (faltings_bound A) k (integral_realization_type A (e.comp (algebraMap K base_field)))
    (fixing_subgroup (e '' K)) :=
    { Y with
      ne_zero := k₀
      exponent := fun l => by rw [hj, mul_nsmul, map_nsmul, Y.exponent, nsmul_zero] }
  obtain ⟨c, ω, c₀, h, low⟩ := (s n).exists_uniform_level_constants (field_count_bound (β n) k) K A e _ F d₁ d₂ hK good _
    (field_count_bound (faltings_bound A) k) X (by unfold field_count_bound polynomial_level_bound; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (polynomial_level_bound_mono (by omega) d₂)))
    ((dvd_mul_right _ _).mul_right _) cover
  obtain ⟨m, C, valid, small, h_arg_8353, classes, table⟩ :=
    abelian_frame_bound (X := X) residue_matrix_bound_1 number_field_matrix_spec
    number_field_extension_condition_holds_15 submodule_group_property cover d₂ hn hK.1 ((number_field_prime_condition_holds_1 K n).2 fun p _ lt q => lt.not_ge
      ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans scaled_ball_mean_le_integral))
    ⟨le_rfl, good⟩ c₀ h low rfl rfl
  simp only [integrality_bound_1]
  refine ⟨m, C, valid, small, h_arg_8353, dvd, fun a ⟨t, ht⟩ => classes a ?_, e, X.Ω, c⁻¹, he,
    X.exi_130,
    inv_ne_zero c₀, table⟩
  rw [ht, ← natCast_zsmul, period_lattice_vector_zsmul, Int.cast_natCast, Nat.cast_smul_eq_nsmul]
  exact Y.exponent t

end NumberFieldEmbeddings_1.regular_derivation_fiberwise_tower_principle
