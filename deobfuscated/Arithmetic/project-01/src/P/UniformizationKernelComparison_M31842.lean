import P.ExistsContinuousLinearEquivUniformizat_M00625
import P.PeriodMapGaloisCompatibility_M61778
import P.UniformizationKernelComparison_M36367
import P.ExistsLargerReducedSystem_M83044
import P.ScaledAdjointEmbedding_M85027
import P.EncardBoundedPolynomialPairsLe_M01825

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Eff_100

theorem The_100.Isw_100.uniformization_kernel_comparison {K : Equ_100} {g k m : ℕ} {c : The_100 g k m} {A B : Abe_100 K}
    (h : c.Isw_100 A) (h' : c.Isw_100 B) : Isomorphic_1 A B :=
  have ⟨a, a₀, ha⟩ := h
  have ⟨b, b₀, hb⟩ := h'
  affine_cover_comparison a b (fun y => (ha y).trans (hb y).symm) a₀ b₀

theorem number_field_theta_table_hypothesis_holds : isomorphic_of_invariant_pair_approximation := by
  rintro K _ n n' g k m m' q d ζ c c' A B v v' exists_integral_tuple_of_valuation_bound h_arg_11133 a b ⟨S, link⟩
  obtain ⟨e, -, -, he, -⟩ := exists_integral_tuple_of_valuation_bound.table
  obtain ⟨A₀, F, Y, a₀, s, t⟩ := v.exists_larger_reduced_system exists_integral_tuple_of_valuation_bound he
  obtain ⟨B₀, F', Y', b₀, s', t'⟩ := v'.exists_larger_reduced_system h_arg_11133 he
  obtain ⟨U, u, u'⟩ := (link.cover_map_prod v exists_integral_tuple_of_valuation_bound.dvd t t').exists_continuous_linear_equiv_uniformization (by
    convert link.symm.cover_map_prod v' exists_integral_tuple_of_valuation_bound.dvd t' t using 1
    ext ⟨P, Q⟩
    exact ⟨fun ⟨p, hp, r⟩ => ⟨p.swap, hp, congrArg Prod.swap r⟩, fun ⟨p, hp, r⟩ => ⟨p.swap, hp, congrArg Prod.swap r⟩⟩)
  exact ((b₀.the_101 (s.uniformization_kernel_comparison s' u u')).the_101 (a.uniformization_kernel_comparison a₀)).uniformization_kernel_comparison b

theorem number_field_degree_bound_condition_1.number_field_bound_of_matrix_bound {β : ℕ → ℕ} {H : ℕ → ℕ → ℕ} (h : number_field_degree_bound_condition_1 β H) :
    theta_pair_valuation_extension_bound β fun n q => 4 ^ H n (q * q) := by
  intro K _ n r r' g k m m' q R ζ c c' A B deg scaled_ball_mean_le_integral hg good v v' exists_integral_tuple_of_valuation_bound h_arg_11133 a b iso
  obtain ⟨e, -, -, he, -⟩ := exists_integral_tuple_of_valuation_bound.table
  obtain ⟨A₀, F, Y, a₀, s, t⟩ := v.exists_larger_reduced_system exists_integral_tuple_of_valuation_bound he
  obtain ⟨B₀, F', Y', b₀, s', t'⟩ := v'.exists_larger_reduced_system h_arg_11133 he
  obtain ⟨χ, hχ⟩ := exists_equivariant_character K
  obtain ⟨N, hN, map⟩ := s.1
  obtain ⟨N', hN', map'⟩ := s'.1
  obtain ⟨T, E, form, hE⟩ := F.exists_polarization_form Y.cover hN map
  obtain ⟨T', E', weight_pairing_identity, hle_121⟩ := F'.exists_polarization_form Y'.cover hN' map'
  obtain ⟨_, ⟨x, rfl⟩, linear, conjugate, small, homogeneous_system_change_of_basis⟩ := h n (q * q) K A₀ e g F (deg.trans (min_le_left _ _)) hg
    ⟨deg.trans (min_le_right _ _), scaled_ball_mean_le_integral⟩ (fun w D lt => (a₀.uniformization_kernel_comparison a).iterated_derivative_bound_of_iso (good.2 w D lt)) B₀ F' χ E E' hχ hE hle_121
    (s.integral_matrix_pair_of_group_action map form hχ) (s'.integral_matrix_pair_of_group_action map' weight_pairing_identity hχ)
    (((b.the_101 iso).the_101 (a₀.uniformization_kernel_comparison a)).uniformization_kernel_comparison b₀)
  have mul (S : Type) [CommRing S] (y z : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ) :
      (y * z).map ((↑) : ℤ → S) = y.map (↑) * z.map (↑) := Matrix.map_mul (f := Int.castRingHom S)
  have one (S : Type) [CommRing S] (y : (Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ)ˣ) :
      y.1.map ((↑) : ℤ → S) * y⁻¹.1.map (↑) = 1 := by
    rw [← mul, Units.mul_inv, Matrix.map_one _ Int.cast_zero Int.cast_one]
  have swap {S : Type} [CommRing S] {y z : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) S} (p : x.1.map (↑) * y = z * x.1.map (↑)) :
      x⁻¹.1.map (↑) * z = y * x⁻¹.1.map (↑) := by
    rw [← Matrix.mul_one (_ * z), ← one S x, ← Matrix.mul_assoc, Matrix.mul_assoc _ z, ← p, ← Matrix.mul_assoc,
      show _ * x.1.map _ = 1 from one S x⁻¹, Matrix.one_mul]
  let U := T.symm ≪≫ₗ toLin'OfInv (one ℝ x⁻¹) (one ℝ x) ≪≫ₗ T'
  have hU (y) : U.toLinearMap (T y) = T' (x.1.map (↑) *ᵥ y) :=
    congrArg (fun z => T' (x.1.map (↑) *ᵥ z)) (T.symm_apply_apply y)
  have hU' (y) : U.symm.toLinearMap (T' y) = T (x⁻¹.1.map (↑) *ᵥ y) :=
    congrArg (fun z => T (x⁻¹.1.map (↑) *ᵥ z)) (T'.symm_apply_apply y)
  have u := s.form_compatibility_of_cover s' hN hN' map map' form weight_pairing_identity linear conjugate hU
  have u' := s'.form_compatibility_of_cover s hN' hN map' map weight_pairing_identity form (swap linear) (fun γ => (swap (conjugate γ).symm).symm) hU'
  refine The_100.exists_paired_label_family v v' (((dvd_mul_right q q).mul_right _).trans exists_integral_tuple_of_valuation_bound.dvd) t t' u u'
    (u.polarization_of_alternating_form hN map form weight_pairing_identity hE hle_121.alternating hU small)
    (u'.polarization_of_alternating_form hN' map' weight_pairing_identity form hle_121 hE.alternating hU' ?_)
  convert homogeneous_system_change_of_basis.conjTranspose_mul_mul_same (x⁻¹.1.map (↑)) using 1
  rw [conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, ← transpose_mul, ← swap linear, transpose_mul,
    ← transpose_map, Matrix.mul_assoc F'.complexᵀ, Matrix.mul_assoc F'.complexᵀ, ← mul, ← mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul,
    Matrix.mul_assoc _ x.1, Units.mul_inv, transpose_one, Matrix.one_mul, Matrix.mul_one]

end NumberFieldEmbeddings_1
