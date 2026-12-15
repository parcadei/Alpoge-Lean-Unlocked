import P.AbsLieMatrixEntryLe_M65984
import P.TraceSpanOfPairedScalars_M56194

set_option autoImplicit false
set_option linter.all false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.ModularLinearAlgebra
open Matrix finite_scale_index.L finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators
open finite_scale_index.ValuationLinearAlgebra.Q (dependent_mul)
open finite_scale_index.LT.A (B)
open finite_scale_index.fib_100 (InvolutionPreservingRepresentation pairing_condition_of_abs_det_le int_mul_vec_cast_rat centralizes_rational_vector)
open finite_scale_index.integral_matrix_polynomial_bound (root_coroot_compatibility intermediate_field_of_polynomial_hypotheses)
open finite_scale_index.Top.IntegralMatrices_2 (ker_mul_vec_eq_bot)
variable {Φ : ℕ → ℕ} {S : DerivationEmbeddingInvariance}
theorem ad_mem_of_mem_span {n : ℕ} {L : IntegralLieBracket n} {s t : Set (complex_coordinate_condition n ℚ)} {V : RootCorootAxioms n} (h : ∀ x ∈ s, ∀ y ∈ t, ad L ℚ x *ᵥ y ∈ V) {x y} (a : x ∈ Submodule.span ℚ s)
    (b : y ∈ Submodule.span ℚ t) : ad L ℚ x *ᵥ y ∈ V :=
  (Submodule.span_le (p := V.comap (ad L ℚ x).mulVecLin)).2 (fun y b => Set.mem_of_eq_of_mem (s := V) (ad_mul_vec_eq_neg_swap (L := L) x y) (V.neg_mem
    ((Submodule.span_le (p := V.comap (ad L ℚ y).mulVecLin)).2 (fun x c => Set.mem_of_eq_of_mem (s := V) (ad_mul_vec_eq_neg_swap (L := L) y x)
      (V.neg_mem (h x c y b))) a))) b
theorem exists_rational_commuting_parameter (g : PolynomialMethods.GradedFractionGenerators Φ) (sp : fib_100.tagged_matrix_inverse_separation_condition) (f670928 : PolynomialMethods.M.idempotent_component_hom Φ) (sub : PolynomialMethods.M.integral_matrix_witness_of_compatibility Φ) : PolynomialMethods.M.product_locus_dimension_bound_1 (PolynomialMethods.mem_succ_of_bounded_iteration Φ) := fun D c 𝔱 R definable_vector_combination => by
  have ch := g.exi_103 definable_vector_combination.1.1
  have nR : D.n ≤ R := definable_vector_combination.1.2.1.1
  obtain ⟨W₀, G, w⟩ : ∃ W₀, Num_100 c 𝔱 W₀ ∧ ∀ W, Num_100 c 𝔱 W → W₀ ≤ W := ⟨sInf {W | Num_100 c 𝔱 W}, ⟨fun x u y v => Submodule.mem_sInf.2 fun W k =>
    k.1 x (Submodule.mem_sInf.1 u W k) y (Submodule.mem_sInf.1 v W k), fun a u => Submodule.mem_sInf.2 fun W k => k.2.1 a u,
      fun U h x r u v => Submodule.mem_sInf.2 fun W k => k.2.2 U h x r u v⟩, fun W k => sInf_le k⟩
  let V (b : ℕ) : RootCorootAxioms D.n := .span ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero '' {a | a ∈ W₀ ∧ ∀ i, |a i| ≤ b})
  have local_congruence_of_intertwining : Monotone V := fun a b l => Submodule.span_mono (Set.image_mono fun x h => ⟨h.1, fun i => (h.2 i).trans (Int.ofNat_le.2 l)⟩)
  have exists_integral_commutator_expansion : ∀ b : ℕ, R ≤ b → ∀ x y : complex_coordinate_condition D.n ℤ, (∀ i, |x i| ≤ b) → (∀ i, |y i| ≤ b) → ad D.L ℤ x *ᵥ y ∈ W₀ → ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x) *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero y ∈ V (b ^ 5) :=
    fun b l x y p q m => Submodule.subset_span ⟨_, ⟨m, PolynomialMethods.M.comparison_threshold_bound (c := fun k => (D.L.c k).map Int.cast) (nR.trans l)
      (fun i j k => (definable_vector_combination.1.2.1.2 i j k).trans (Int.ofNat_le.2 l)) p q⟩, coordinate_mul_vec_identity x y⟩
  obtain ⟨k, l, st⟩ := PolynomialMethods.M.trace_span_of_paired_scalars (fun k => V (Φ (Φ R) ^ 5 ^ k)) fun a b l =>
    local_congruence_of_intertwining (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by norm_num) l))
  have shifted_commutator_sandwich_eq_zero := g.pow R (a := 5) (c := k)
  have mul_106 := g.pow (Φ (Φ R)) (a := Φ (Φ R)) (c := 5 ^ k)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := Nat.le_self_pow (pow_pos (show 0 < 5 by norm_num) k).ne' (Φ (Φ R))
  simp only [pow_succ 5, pow_mul] at st
  generalize Φ (Φ R) ^ 5 ^ k = b at st mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  obtain ⟨e, contract_wedge⟩ := analytic_matrix_data.MatrixNorms.ex D
  have q : ∀ x : complex_coordinate_condition D.n ℚ, e *ᵥ cartier_operator_of_perfect_field x = 0 ↔ ∀ y ∈ D.X, centralizes_rational_vector D y x := fun x =>
    ⟨fun h y m => by have := (contract_wedge.2 (cartier_operator_of_perfect_field x)).2 y m; rwa [h, sub_zero] at this,
      fun h => analytic_matrix_data.MatrixNorms.val contract_wedge (zero_mem _) fun y m => by rw [sub_zero]; exact h y m⟩
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℤ (complex_coordinate_condition D.n ℤ), ∀ a, a ∈ W ↔ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ V b :=
    ⟨((V b).restrictScalars ℤ).comap ((Algebra.linearMap ℤ ℚ).compLeft (Fin D.n)), fun _ => Iff.rfl⟩
  have mem_span_bounded_kernel_vectors := (PolynomialMethods.K.box_parametrization_principle.number_field_valuation_property_holds (Fin D.n) (Φ R) (Set.range fun i j => (e i j : ℂ)) (ch.1.trans ch.2.1) ((Fintype.card_fin _).trans_le (by omega)) (by
    rintro _ ⟨i, rfl⟩ j; exact (f670928 D R e definable_vector_combination.1 contract_wedge).1 i j.1)).1
  have t : Num_100 c 𝔱 W := by
    refine ⟨fun x u y v => ?_, fun a h => ?_, fun U h x r u v => ?_⟩ <;> rw [hW]
    · rw [coordinate_mul_vec_identity]
      refine ad_mem_of_mem_span ?_ ((hW x).1 u) ((hW y).1 v)
      rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩
      exact st (exists_integral_commutator_expansion b (by omega) x y p.2 q.2 (G.1 x p.1 y q.1))
    · refine (AddSubgroup.closure_le (V b).toAddSubgroup).2 ?_ (mem_span_bounded_kernel_vectors (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) ((PolynomialMethods.M.row_orthogonality_iff_mul_vec_zero e _).2 ((q _).2 h)) fun i => Rat.den_intCast _)
      rintro x ⟨p, r⟩
      obtain ⟨x, rfl⟩ : ∃ y, x = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero y := ⟨fun i => (x i).num, funext fun i => (Rat.coe_int_num_of_den_eq_one (r i).1).symm⟩
      refine local_congruence_of_intertwining ((g.image_mem_of_dual_frames (j := 1)).trans ad_mul_vec_eq_inclusion_mul_ad_mul_projection) (Submodule.subset_span ⟨x, ⟨G.2.1 x ((q _).1 ((PolynomialMethods.M.row_orthogonality_iff_mul_vec_zero e _).1 p)), fun i => ?_⟩, rfl⟩)
      exact_mod_cast (show |(x i : ℚ)| ≤ PolynomialMethods.A 1 (Φ R) from (r i).2)
    obtain ⟨D₁, h_arg_2064, φ, z, affine_lie_morphism_of_torsion_fixed, -, s, -⟩ := sub D c 𝔱 R definable_vector_combination U r
    obtain ⟨x, rfl⟩ := (affine_lie_morphism_of_torsion_fixed.affine_lie_morphism_of_torsion_fixed.2.2 x).1 v
    rw [coordinate_mul_vec_identity]
    refine ad_mem_of_mem_span ?_ (definable_vector_combination.2.2.2 u) (PolynomialMethods.M.mul_vec_mem_span_columns φ x)
    rintro _ ⟨m, a, rfl, p⟩ _ ⟨j, rfl⟩
    refine local_congruence_of_intertwining ((g.pow (Φ R) (a := Φ R) (c := 5)).trans ad_mul_vec_eq_inclusion_mul_ad_mul_projection) (exists_integral_commutator_expansion (Φ R) ch.2.1 a (φ *ᵥ Pi.single j 1) (fun i => (p i).trans (Int.ofNat_le.2 ch.2.1))
      (fun i => ?_) (G.2.2 U a _ r m ((affine_lie_morphism_of_torsion_fixed.affine_lie_morphism_of_torsion_fixed.2.2 _).2 ⟨_, rfl⟩)))
    rw [mulVec_single_one]
    exact ((PolynomialMethods.K.box_parametrization_principle.arithmetic_valuation_condition_holds _ _ (PolynomialMethods.M.exists_bounded_annihilator_rat (s i j))).2.2.2.2.2.2 _ rfl).2
  obtain ⟨d, d0, adjoin_image_eq_top_of_base_change⟩ := gen sp definable_vector_combination.2.1
  let E : Matrix {a : complex_coordinate_condition D.n ℤ // a ∈ W₀ ∧ ∀ i, |a i| ≤ b} (Fin D.n) ℤ := of fun a => a.1
  obtain ⟨r, l, f, k, z, u⟩ := PolynomialMethods.lattice_hermite_polynomial.row_100 (PolynomialMethods.lattice_hermite_polynomial.regular_function_field_of_card_le_1 (Fintype.card_fin D.n).le E)
  refine ⟨_, (PolynomialMethods.M.nat_abs_det_le g (R := Φ (Φ (Φ R))) (show 65536 ≤ _ by omega) (by omega) (E := E.submatrix f k) fun i j =>
    ((f i).2.2 _).trans (Int.ofNat_le.2 mul_106)).trans (by omega), Int.natAbs_pos.2 z, fun W' m i => w W' m ((Submodule.span_le (p := W₀)).2
      (by rintro _ ⟨a, rfl⟩; exact a.2.1) (PolynomialMethods.M.relation_height_data E f k (fun y h => funext fun j => ?_) i))⟩
  exact PolynomialMethods.M.coordinate_eq_zero_of_single_mem_span d0 (s := {a | a ∈ W₀ ∧ ∀ i, |a i| ≤ b}) (fun a p => congrFun (u y h) ⟨a, p⟩) ((hW _).1 (adjoin_image_eq_top_of_base_change _ t j))

end finite_scale_index.ValuationLinearAlgebra.ModularLinearAlgebra
