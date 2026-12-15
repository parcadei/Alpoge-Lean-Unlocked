import P.ArithmeticFunctionFamily_M23320
import P.GermValueMul_M27053
import P.ExistsCommonPolynomialDenominator_M63649

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.AnalyticMatrixFamily
open Matrix SiegelGeometry int_102
open W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over BoundedCentralizerWitness ThetaLevelHypotheses Pair rational_matrix_bound_2)
open polynomial_differentiation_condition_1 (eval_ratio_field_descent auxiliary_matrix_minor quadratic_forms_eq_sum_embeddings LieEndomorphismCompatibility IterateGrowthBounds commute_or_bounded_common_multiple level_period_relation FilteredValuationUnit pairing_condition_of_abs_det_le)
variable {m g g' X Y B₁ : ℕ}
section
variable {R R' : Type} [CommRing R] [CommRing R'] {ψ e e₂ A A' : transform_compatible m R} {B B' : upper_half_plane_relation g' R} {S T : Matrix (power_series_order_ideal g) (Fin m ⊕ power_series_order_ideal g') R}
  {S' T' : Matrix (Fin m ⊕ power_series_order_ideal g') (power_series_order_ideal g) R}
variable (S S') in
def exists_rational_intertwiner_of_weight_vanishing : transform_compatible m R × upper_half_plane_relation g' R →ₗ[R] upper_half_plane_relation g R where
  toFun x := S * fromBlocks x.1 0 0 x.2 * S'
  map_add' x y := by rw [← Matrix.add_mul, ← Matrix.mul_add, fromBlocks_add]; simp
  map_smul' c x := by rw [← Matrix.smul_mul, ← Matrix.mul_smul, fromBlocks_smul]; simp
theorem theta_translate_eq_exp_mul : exists_rational_intertwiner_of_weight_vanishing S S' (A, B) = S * fromBlocks A 0 0 B * S' := rfl
theorem map_rational_intertwiner (f : R →+* R') : (exists_rational_intertwiner_of_weight_vanishing S S' (A, B)).map f = exists_rational_intertwiner_of_weight_vanishing (S.map f) (S'.map f) (A.map f, B.map f) := by
  simp [theta_translate_eq_exp_mul, Matrix.map_mul, fromBlocks_map]
variable (ψ e S S') in
abbrev ControlledFiberMap : Prop := OrthogonalTripotentDecomposition (fromBlocks ψ 0 0 (-J (Fin g') R)) (fromBlocks e 0 0 1) S S'
variable (F : ControlledFiberMap ψ e S S') (F' : ControlledFiberMap ψ e₂ T T')
include F
theorem ControlledFiberMap.map (f : R →+* R') : ControlledFiberMap (ψ.map f) (e.map f) (S.map f) (S'.map f) := by
  simpa [fromBlocks_map, Matrix.map_neg _ (map_neg f)] using OrthogonalTripotentDecomposition.map F f
theorem quadratic_bracket_valuation_bound : exists_rational_intertwiner_of_weight_vanishing T S' (A, B) * exists_rational_intertwiner_of_weight_vanishing S T' (A', B') = exists_rational_intertwiner_of_weight_vanishing T T' (A * e * A', B * B') := by
  simp [theta_translate_eq_exp_mul, F.mul, fromBlocks_multiply]
theorem block_intertwiner_trace : (exists_rational_intertwiner_of_weight_vanishing S S' (A, B)).trace = (A * e).trace + B.trace := by simp [theta_translate_eq_exp_mul, F.trdeg_of_independent_coordinate_polynomials, fromBlocks_multiply, trace_block_diagonal]
theorem intertwiner_place_specialization (a : matrix_pair_compatibility_1 ψ A (-A)) (b : PlaceSpecialization B) : PlaceSpecialization (exists_rational_intertwiner_of_weight_vanishing S S' (A, B)) :=
  compatible_neg_iff_skew_adjoint.1 ((F.exists_spanning_families_of_power_bound F (a.block_diagonal_adjoint (compatible_neg_iff_skew_adjoint.2 b))).trans (congrArg _ (map_neg (exists_rational_intertwiner_of_weight_vanishing S S') (A, B))))
theorem intertwiner_eq_iff_corner_eq : exists_rational_intertwiner_of_weight_vanishing S S' (A, B) = exists_rational_intertwiner_of_weight_vanishing S S' (A', B) ↔ e * A * e = e * A' * e := (F.ext F).trans (by simp [fromBlocks_multiply])
end
theorem pos_def_block_diagonal_1 {κ ι : Type} [Fintype κ] [Fintype ι] {P : Matrix κ κ ℝ} {Q : Matrix ι ι ℝ} (a : P.PosDef) (b : Q.PosDef) :
    (fromBlocks P 0 0 Q).PosDef := .of_dotProduct_mulVec_pos (a.1.fromBlocks conjTranspose_zero b.1) fun x n => by
  rw [← Sum.elim_comp_inl_inr x] at n ⊢
  simp only [fromBlocks_mulVec, star_trivial, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add,
    sumElim_dotProduct_sumElim]
  by_cases c : x ∘ Sum.inl = 0
  · exact add_pos_of_nonneg_of_pos (a.posSemidef.dotProduct_mulVec_nonneg _) (b.dotProduct_mulVec_pos fun d => n (by rw [c, show x ∘ Sum.inr = 0 from d]; simp))
  · exact add_pos_of_pos_of_nonneg (a.dotProduct_mulVec_pos c) (b.posSemidef.dotProduct_mulVec_nonneg _)
variable {D : IsHypersurfacePresentation} {ρ : Fin D.n → transform_compatible m ℚ} {ψ a e' e₂ : transform_compatible m ℚ} {z : transform_compatible m ℝ} {t : Fin 2 → transform_compatible D.n ℚ} {e : Fin 2 → transform_compatible m ℚ}
  {x x' y : complex_coordinate_condition D.n ℝ} {q : ℚ} {i i' : Fin 2} {l l' : transform_compatible D.n ℚ} {S T : Matrix (power_series_order_ideal g) (Fin m ⊕ power_series_order_ideal g') ℚ}
  {S' T' : Matrix (Fin m ⊕ power_series_order_ideal g') (power_series_order_ideal g) ℚ} {σ σ' : WittCoordinateLift g'}
variable (ρ z S S' σ) in
def uniform_points_of_uniform_bounds (x : complex_coordinate_condition D.n ℝ) : WittCoordinateLift g := Classical.epsilon fun τ => τ ∈ exi_130 g ∧ complex_of_rooted_direction_system τ = exists_rational_intertwiner_of_weight_vanishing (siegel_lattice_integrality S) (siegel_lattice_integrality S') (real_coordinate_matrix_1 ρ z x, complex_of_rooted_direction_system σ)
theorem exists_common_block_denominator (d : auxiliary_matrix_minor Y S) (d' : auxiliary_matrix_minor Y S') : ∃ N : ℕ, 0 < N ∧ N ≤ Y * Y ∧ (∀ M : Matrix (Fin m ⊕ power_series_order_ideal g') (Fin m ⊕ power_series_order_ideal g') ℚ, Z M → Z ((N : ℚ) • (S * M * S'))) ∧
    ∀ M : upper_half_plane_relation g ℚ, Z M → Z ((N : ℚ) • (S' * M * S)) := by
  obtain ⟨k, a, b, h⟩ := singleton_minor_iff_exists_multiplier.1 d
  obtain ⟨k', a', b', h'⟩ := singleton_minor_iff_exists_multiplier.1 d'
  refine ⟨k * k', Nat.mul_pos a a', Nat.mul_le_mul b b', fun M u => ?_, fun M u => ?_⟩
  · simpa [smul_smul, mul_comm] using (h.mul u).mul h'
  · simpa [smul_smul] using (h'.mul u).mul h
variable (R : LieRepresentationData ρ ψ a z y t e X q) (V : Ari_100 ρ ψ a e' z e y q i l) (F : ControlledFiberMap ψ e' S S') (hσ : σ ∈ exi_130 g')
include R V F hσ
theorem uniform_point_mem_relation (hx : x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) : uniform_points_of_uniform_bounds ρ z S S' σ x ∈ exi_130 g ∧ complex_of_rooted_direction_system (uniform_points_of_uniform_bounds ρ z S S' σ x) = exists_rational_intertwiner_of_weight_vanishing (siegel_lattice_integrality S) (siegel_lattice_integrality S') (real_coordinate_matrix_1 ρ z x, complex_of_rooted_direction_system σ) := by
  have G : ControlledFiberMap (bifiltration_and_deriv_compatibility_of_over ψ) (bifiltration_and_deriv_compatibility_of_over e') (siegel_lattice_integrality S) (siegel_lattice_integrality S') := F.map (Rat.castHom ℝ)
  obtain ⟨-, a1, a2, a3, -⟩ := V.mv x hx
  obtain ⟨evr_100, -, blm_100, -⟩ := (coefficient_norm_estimate g').1 σ hσ
  refine Classical.epsilon_spec (Sym_100.MatrixTopology_1.exists_cone_preimage ?_ ?_)
  · rw [quadratic_bracket_valuation_bound G, mul_assoc, a2.eq, ← mul_assoc, ← sq, a1, evr_100]
    exact (map_neg (exists_rational_intertwiner_of_weight_vanishing _ _) (bifiltration_and_deriv_compatibility_of_over e', 1)).trans (by rw [theta_translate_eq_exp_mul, G.matrix_evaluations_eq_on_domain, G.i])
  have := (pos_def_block_diagonal_1 (zero_free_polydisc_iff_ring_bifiltration R hx.1) blm_100).conjTranspose_mul_mul_same (B := siegel_lattice_integrality S') fun u v c => by
    simpa [G.i] using congrArg (siegel_lattice_integrality S *ᵥ ·) c
  rwa [theta_translate_eq_exp_mul, ← G.q, show fromBlocks (bifiltration_and_deriv_compatibility_of_over ψ) 0 0 (-J (Fin g') ℝ) * fromBlocks (real_coordinate_matrix_1 ρ z x) 0 0 (complex_of_rooted_direction_system σ) * fromBlocks (bifiltration_and_deriv_compatibility_of_over e') 0 0 1 =
    fromBlocks (bifiltration_and_deriv_compatibility_of_over ψ * coordinate_exponent_2 ρ z x) 0 0 (finite_type_of_open_fiber_point σ) * fromBlocks (bifiltration_and_deriv_compatibility_of_over e') 0 0 1 by simp [fromBlocks_multiply, a3, finite_type_of_open_fiber_point], Matrix.mul_assoc,
    Matrix.mul_assoc, G.r, ← Matrix.mul_assoc]
theorem commuting_span_involution_bound (o : D.OrderedFamilyIso D l ∧ l * l = 1 ∧ rational_matrix_bound_2 Y l) (d : auxiliary_matrix_minor Y S) (d' : auxiliary_matrix_minor Y S') (h_le_4436 : X ≤ Y) {Z₁ : Set (upper_half_plane_relation g' ℤ)}
    (s : complex_of_rooted_direction_system σ ∈ Submodule.span ℝ (real_matrix_of_int '' Z₁)) (s' : ∀ A ∈ Z₁, eval_ratio_field_descent A ≤ Y ∧ PlaceSpecialization A ∧ ∀ A' ∈ Z₁, A * A' = A' * A)
    (hB : (Y + 2) ^ (2 * (m * (1 + m) + m) + 6) ≤ B₁) : IterateGrowthBounds D l (fun k => exists_rational_intertwiner_of_weight_vanishing S S' (ρ k, 0)) (uniform_points_of_uniform_bounds ρ z S S' σ) B₁ q := by
  have p := R.pair.1
  have G : ControlledFiberMap (bifiltration_and_deriv_compatibility_of_over ψ) (bifiltration_and_deriv_compatibility_of_over e') (siegel_lattice_integrality S) (siegel_lattice_integrality S') := F.map (Rat.castHom ℝ)
  have r : ∀ v, commute_or_bounded_common_multiple D (fun k => exists_rational_intertwiner_of_weight_vanishing S S' (ρ k, 0)) v = exists_rational_intertwiner_of_weight_vanishing (siegel_lattice_integrality S) (siegel_lattice_integrality S') (optional_sum_weight ρ v, 0) := fun v => by
    rw [optional_sum_weight, ← LinearMap.inl_apply (R := ℝ), map_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [map_smul, map_smul]; exact congrArg _ ((map_rational_intertwiner (Rat.castHom ℝ)).trans (by rw [Matrix.map_zero _ (map_zero _)]; rfl))
  have eval_product_coeff_relation : bifiltration_and_deriv_compatibility_of_over e' * bifiltration_and_deriv_compatibility_of_over e' = bifiltration_and_deriv_compatibility_of_over e' := (over_mul _ _).symm.trans (congrArg bifiltration_and_deriv_compatibility_of_over V.id.1)
  have r2 : ∀ v, aeval_eq_zero_iff_of_prime_relation l v = v → (commute_or_bounded_common_multiple D (fun k => exists_rational_intertwiner_of_weight_vanishing S S' (ρ k, 0)) v ^ 2).trace = (optional_sum_weight ρ v ^ 2 * bifiltration_and_deriv_compatibility_of_over e').trace := fun v f => by
    rw [r, sq, quadratic_bracket_valuation_bound G, block_intertwiner_trace G, mul_zero, trace_zero, add_zero, mul_assoc, mul_assoc, (V.adjoint_commutator_estimate v f).eq, ← mul_assoc (bifiltration_and_deriv_compatibility_of_over e'), eval_product_coeff_relation,
      ← (V.adjoint_commutator_estimate v f).eq, sq, mul_assoc]
  generalize hk : 2 * (m * (1 + m) + m) = k at hB
  have evr_100 : Y * Y * Y ≤ (Y + 2) ^ (k + 6) ∧ Y ≤ (Y + 2) ^ (k + 6) ∧ (Y * Y) ^ 2 * ((Y + 2) ^ k + Y) ≤ (Y + 2) ^ (k + 6) := by
    have u : 0 < (Y + 2) ^ k := by positivity
    have w : (Y * Y) ^ 2 ≤ (Y + 2) ^ 4 := by rw [← sq, ← pow_mul]; exact Nat.pow_le_pow_left (by omega) _
    refine ⟨le_trans (by nlinarith) (Nat.pow_le_pow_right (i := 3) (by omega) (by omega)),
      le_trans (by omega) (Nat.le_self_pow (by omega) _), (Nat.mul_le_mul w (show _ ≤ (Y + 2) ^ k * (Y + 2) ^ 2 by nlinarith)).trans_eq (by ring)⟩
  replace evr_100 := And.intro (evr_100.1.trans hB) (And.intro (evr_100.2.1.trans hB) (evr_100.2.2.trans hB))
  obtain ⟨N, n0, n1, power_growth_estimate_of_le_pow, -⟩ := exists_common_block_denominator d d'
  have norm_sub_real_le_one_add_im : ∀ j, Z (a ^ j) := fun j => by
    obtain ⟨c, u, v, w⟩ := singleton_minor_iff_exists_multiplier.1 R.den.2.2.2.1
    rw [le_antisymm v u, Nat.cast_one, one_smul] at w
    induction j with
    | zero => exact map_zeta_ratio_inv_action
    | succ j ih => exact pow_succ a j ▸ ih.mul w
  let U : Set (upper_half_plane_relation g ℤ) := {A | ∃ b ∈ Algebra.adjoin ℚ {a}, ∃ c ∈ insert 0 Z₁, matrix_pair_compatibility_1 ψ b (-b) ∧ (-b * b * e').trace ≤ (X + 2) ^ k ∧
    prime_dvd_of_deriv_eq_zero_of_residue_eq_zero A = (N : ℚ) • exists_rational_intertwiner_of_weight_vanishing S S' (b, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero c)}
  have re : ∀ {A b c}, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero A = (N : ℚ) • exists_rational_intertwiner_of_weight_vanishing S S' (b, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero c) → real_matrix_of_int A = (N : ℝ) • exists_rational_intertwiner_of_weight_vanishing (siegel_lattice_integrality S) (siegel_lattice_integrality S') (bifiltration_and_deriv_compatibility_of_over b, real_matrix_of_int c) := fun {A b c} w => by
    have u : ∀ {g} (A : upper_half_plane_relation g ℤ), real_matrix_of_int A = siegel_lattice_integrality (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero A) := fun A => Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
    rw [u, u, w]
    exact (Matrix.ext fun _ _ => Rat.cast_mul _ _ : _ = ((N : ℚ) : ℝ) • siegel_lattice_integrality _).trans (congrArg₂ _ (Rat.cast_natCast N) (map_rational_intertwiner _))
  have gen : ∀ b ∈ Algebra.adjoin ℚ {a}, ∀ c ∈ insert 0 Z₁, Z b → matrix_pair_compatibility_1 ψ b (-b) → (-b * b * e').trace ≤ (X + 2) ^ k →
      exists_rational_intertwiner_of_weight_vanishing (siegel_lattice_integrality S) (siegel_lattice_integrality S') (bifiltration_and_deriv_compatibility_of_over b, real_matrix_of_int c) ∈ Submodule.span ℝ (real_matrix_of_int '' U) := fun b u c v w j o =>
    let ⟨A, h⟩ := (power_growth_estimate_of_le_pow _ (w.block_diagonal_adjoint (adjoint_conjugate_bracket_coordinates c))).ex
    (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℝ).2 n0.ne')).1 (Submodule.subset_span ⟨A, ⟨b, u, c, v, j, o, h⟩, re h⟩)
  have s0 : ∀ c ∈ insert 0 Z₁, eval_ratio_field_descent c ≤ Y ∧ PlaceSpecialization (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero c) ∧ ∀ c' ∈ insert 0 Z₁, c * c' = c' * c := by
    rintro c (rfl | u)
    · simp [eval_ratio_field_descent, PlaceSpecialization]
    refine ⟨(s' c u).1, ?_, Set.forall_mem_insert.2 ⟨by simp, (s' c u).2.2⟩⟩
    rw [PlaceSpecialization, ← map_J _ (Int.castRingHom ℚ), ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add _),
      (s' c u).2.1, Matrix.map_zero _ (map_zero _)]
  refine ⟨⟨o.1, o.2.1, support_bound_mono o.2.2 evr_100.2.1, fun j => support_bound_mono (auxiliary_minor_mul (auxiliary_minor_mul d (auxiliary_minor_from_blocks (support_bound_mono (R.den.1 j) h_le_4436) fun _ _ => zero_mem _)) d')
    evr_100.1, R.fraction_field_evaluation.1⟩, fun v v' f f' => ⟨r v ▸ intertwiner_place_specialization G (optional_weight_skew p v) (by simp [PlaceSpecialization]), ?_⟩, ⟨exists_rational_intertwiner_of_weight_vanishing (siegel_lattice_integrality S) (siegel_lattice_integrality S') (z, complex_of_rooted_direction_system σ), U, ?_, ?_,
      fun x hx => ⟨(uniform_point_mem_relation R V F hσ hx).1, by rw [(uniform_point_mem_relation R V F hσ hx).2, r, ← map_smul, ← map_add]; simp [real_coordinate_matrix_1]⟩⟩, fun x hx v f =>
    ⟨fun u => (r2 v f).trans ((V.mv x hx).2.2.2.2 v u f), fun u => ?_⟩⟩
  · rw [r, r, r, quadratic_bracket_valuation_bound G, quadratic_bracket_valuation_bound G, ← map_sub, Prod.mk_sub_mk, sub_self, intertwiner_eq_iff_corner_eq G, weight_bracket_eq_commutator p, (V.adjoint_commutator_estimate v f).eq, (V.adjoint_commutator_estimate v' f').eq,
      mul_assoc _ (optional_sum_weight ρ v), mul_assoc _ (optional_sum_weight ρ v'), ← mul_sub, ← mul_assoc, eval_product_coeff_relation]
  · rw [← Prod.fst_add_snd (z, complex_of_rooted_direction_system σ), map_add]
    refine add_mem ((Submodule.span_le (p := .comap (exists_rational_intertwiner_of_weight_vanishing (siegel_lattice_integrality S) (siegel_lattice_integrality S') ∘ₗ .inl ℝ _ _) (.span ℝ (real_matrix_of_int '' U)))).2 ?_ (exists_nonzero_unit_weight_parametrization R))
      ((Submodule.span_le (p := .comap (exists_rational_intertwiner_of_weight_vanishing (siegel_lattice_integrality S) (siegel_lattice_integrality S') ∘ₗ .inr ℝ _ _) (.span ℝ (real_matrix_of_int '' U)))).2 ?_ s)
    · rintro _ ⟨j, u, v, rfl⟩
      have := gen (a ^ j) (pow_mem (Algebra.self_mem_adjoin_singleton ℚ a) j) 0 (.inl rfl) (norm_sub_real_le_one_add_im j)
        (v.neg_pow a ▸ (compatible_neg_iff_skew_adjoint.2 p.cm.2.2.1).pow j) (v.neg_pow a ▸ hk ▸ trace_power_bound R V u)
      rwa [rational_transform_eq, map_pow, show real_matrix_of_int (0 : upper_half_plane_relation g' ℤ) = 0 from Matrix.map_zero _ Int.cast_zero] at this
    · rintro _ ⟨c, u, rfl⟩
      have := gen 0 (zero_mem _) c (.inr u) (fun _ _ => zero_mem _) (by simp [matrix_pair_compatibility_1]) (by simp; positivity)
      rwa [rational_transform_eq, map_zero] at this
  · rintro A ⟨b, u, c, v, j, o, h⟩
    have be := commute_of_mem_adjoin V.id.2.2.1.symm u
    have sp := intertwiner_place_specialization F j (s0 c v).2.1
    refine ⟨Int.cast_le (R := ℚ).1 ?_, integer_matrix_map_injective ?_, ?_, fun v f => ?_⟩
    · have w : (-prime_dvd_of_deriv_eq_zero_of_residue_eq_zero c * prime_dvd_of_deriv_eq_zero_of_residue_eq_zero c).trace ≤ Y := by
        rw [← descent_eq_neg_trace (compatible_neg_iff_skew_adjoint.2 (s0 c v).2.1), eval_ratio_map, eq_intCast]; exact_mod_cast (s0 c v).1
      rw [← eq_intCast (Int.castRingHom ℚ), ← eval_ratio_map, show A.map _ = _ from h, quadratic_invariant_smul, descent_eq_neg_trace (compatible_neg_iff_skew_adjoint.2 sp), ← map_neg, Prod.neg_mk,
        quadratic_bracket_valuation_bound F, block_intertwiner_trace F, mul_assoc (-b), be, ← mul_assoc, mul_assoc _ e', V.id.1]
      refine (mul_le_mul_of_nonneg_left (add_le_add o w) (sq_nonneg _)).trans ?_
      exact_mod_cast (Nat.mul_le_mul (Nat.pow_le_pow_left n1 2) (Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) k) Y)).trans evr_100.2.2
    · rw [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, map_J, transpose_map, show A.map _ = _ from h, transpose_smul,
        smul_mul_assoc, mul_smul_comm, ← smul_add, sp, smul_zero, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Matrix.map_zero _ (map_zero _)]
    · rintro A' ⟨b', u', c', v', -, -, h'⟩
      refine integer_matrix_map_injective (Matrix.map_mul.trans (.trans ?_ Matrix.map_mul.symm))
      rw [show A.map _ = _ from h, show A'.map _ = _ from h', smul_mul_smul_comm, smul_mul_smul_comm, quadratic_bracket_valuation_bound F, quadratic_bracket_valuation_bound F, ← Matrix.map_mul,
        ← Matrix.map_mul, (s0 c v).2.2 c' v', ← be, ← commute_of_mem_adjoin V.id.2.2.1.symm u', mul_assoc, mul_assoc,
        commute_of_mem_adjoin (commute_of_mem_adjoin rfl u).symm u']
    have : Commute (bifiltration_and_deriv_compatibility_of_over b) (optional_sum_weight ρ v) := Commute.sum_right _ _ _ fun k _ => Commute.smul_right
      (Commute.map (commute_of_mem_adjoin (p.lie k k).2.2.symm u).symm rational_matrix_to_real_1) _
    rw [re h, r, smul_mul_assoc, mul_smul_comm, quadratic_bracket_valuation_bound G, quadratic_bracket_valuation_bound G, mul_zero, zero_mul, (V.adjoint_commutator_estimate v f).eq, ← over_mul, ← be, over_mul,
      mul_assoc, mul_assoc, this.eq]
  have c : Commute (optional_sum_weight ρ v) (optional_sum_weight ρ x) := (sub_eq_zero.1 ((weight_bracket_eq_commutator p x v).symm.trans (by rw [u, coordinate_map_eq_sum, map_zero]))).symm
  have := weighted_sum_on_count_fibre (zero_free_polydisc_iff_ring_bifiltration R hx.1) (zero_free_polydisc_iff_ring_bifiltration R hx.1) (commute_coordinate_exponent p (commute_of_representation p v) c).eq (optional_weight_skew p v) eval_product_coeff_relation V.id.2.1.r ((V.mv x hx).2.2.1.smul_right _).exp_right
  have w := trace_ratio_eq R hx.1 v
  rw [L.affine_map_intertwines, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, u, mulVec_zero, smul_zero, add_zero] at w
  rw [neg_mul, neg_mul, trace_neg, trace_neg] at this
  rw [r2 v f, sq]
  exact (this.trans w).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (h_le_4436.trans evr_100.2.1)) (Int_101.quadratic_form_nonneg_of_mem hx.1 v))
theorem exists_bounded_period_matrix (V' : Ari_100 ρ ψ a e₂ z e y q i' l') (F' : ControlledFiberMap ψ e₂ T T') (hσ' : σ' ∈ exi_130 g') (hx : x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) (hx' : x' ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l'))
    (d : auxiliary_matrix_minor Y T) (d' : auxiliary_matrix_minor Y S') {φ φ' φ''} (b : auxiliary_matrix_minor Y φ) (o : φ' * φ = fromBlocks e' 0 0 1) (u : fromBlocks e₂ 0 0 1 * φ = φ)
    (v : φ * fromBlocks e' 0 0 1 = φ) (c : siegel_lattice_integrality φ * fromBlocks (real_coordinate_matrix_1 ρ z x) 0 0 (complex_of_rooted_direction_system σ) = fromBlocks (real_coordinate_matrix_1 ρ z x') 0 0 (complex_of_rooted_direction_system σ') * siegel_lattice_integrality φ)
    (j : matrix_pair_compatibility_1 (fromBlocks ψ 0 0 (-J (Fin g') ℚ)) φ φ'') (w : (φ'' * φ).trace ≤ Y) (hB : (Y + 2) ^ 3 ≤ B₁) :
    level_period_relation B₁ (uniform_points_of_uniform_bounds ρ z S S' σ x) (uniform_points_of_uniform_bounds ρ z T T' σ' x') (T * φ * S') := by
  refine ⟨(isUnit_det_of_left_inverse (B := S * φ' * T') (by rw [F'.mul, mul_assoc φ', u, o, F.matrix_evaluations_eq_on_domain, F.i])).ne_zero,
    support_bound_mono (auxiliary_minor_mul (auxiliary_minor_mul d b) d') (le_trans (by nlinarith) hB), ?_, ?_⟩
  · rw [F.eval_ratio_field_descent F' j, mul_assoc φ'', u, mul_assoc, v]
    exact w.trans (Nat.cast_le.2 ((le_trans (by omega) (Nat.le_self_pow (by omega) _)).trans hB))
  rw [(uniform_point_mem_relation R V F hσ hx).2, (uniform_point_mem_relation R V' F' hσ' hx').2, theta_translate_eq_exp_mul, theta_translate_eq_exp_mul, show toR (T * φ * S') = siegel_lattice_integrality T * siegel_lattice_integrality φ * siegel_lattice_integrality S' by
    rw [← Matrix.map_mul, ← Matrix.map_mul]; rfl, (OrthogonalTripotentDecomposition.map F _).mul, (OrthogonalTripotentDecomposition.map F' _).mul, ← Matrix.map_mul (L := φ), v, c,
    mul_assoc _ _ (siegel_lattice_integrality φ), ← Matrix.map_mul, u]

end finite_scale_index.is_adjoint_weight_basis.AnalyticMatrixFamily
