import P.MatrixCorrespondenceIffIntertwining_M49118

namespace NumberFieldEmbeddings_1

open Matrix Eff_100 finite_place_sum.ControlledFiberMap CategoryTheory

variable {K : Equ_100} {A B : Abe_100 K} {e : Alg_100 →+* ℂ} {g g' : ℕ}

abbrev preserves_translated_thresholds_1 (φ : TranslatedThresholdFamily A →+ TranslatedThresholdFamily B) : Prop := PairedCoreHypotheses.CommutingLefschetzData (A := commuting_span_involution_bound A) (B := commuting_span_involution_bound B) φ

private theorem map_injective_1 : Function.Injective (WittCoordinateLift.map A e rfl : TranslatedThresholdFamily A →+ _) := PairedCoreHypotheses.point_map_injective (commuting_span_involution_bound A) e rfl

namespace Com_100

private theorem projective_matrix_descent (F : Com_100 A e g) (F' : Com_100 B e g') {φ : TranslatedThresholdFamily A →+ TranslatedThresholdFamily B}
    (h : preserves_translated_thresholds_1 φ) : ∃ T : Matrix _ _ ℂ, ∀ P z, WittCoordinateLift.map A e rfl P = F.exp z →
      WittCoordinateLift.map B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  obtain ⟨T, k⟩ := lefschetz_map_apply (A := commuting_span_involution_bound A) (B := commuting_span_involution_bound B) (e := e) (t := F.parameter) (t' := F'.parameter)
    (u := F.exp) (u' := F'.exp) h ⟨F.exp_parameter_spec.1, F.exp_parameter_spec.2, F.exp_parameter_spec.3, F.exp_parameter_spec.4⟩
    ⟨F'.exp_parameter_spec.1, F'.exp_parameter_spec.2, F'.exp_parameter_spec.3, F'.exp_parameter_spec.4⟩
  exact ⟨T, fun P z p => (PairedCoreHypotheses.maximal_valuation_difference.ext_map_witt_lift h rfl rfl P).symm.trans ((congrArg _ p).trans (k z))⟩

private theorem exists_hom_of_period_map [NumberField K] (F : Com_100 A e g) (F' : Com_100 B e g') {T : Matrix _ _ ℂ}
    (k : ∀ z, F.exp z = 0 → F'.exp (T *ᵥ z) = 0) : ∃ φ : TranslatedThresholdFamily A →+ TranslatedThresholdFamily B, preserves_translated_thresholds_1 φ ∧
      ∀ P z, WittCoordinateLift.map A e rfl P = F.exp z → WittCoordinateLift.map B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  exact abelian_uniformization_criterion (A := commuting_span_involution_bound A) (B := commuting_span_involution_bound B) (u := F.exp) (u' := F'.exp)
    ⟨F.exp_parameter_spec.1, F.exp_parameter_spec.2, F.exp_parameter_spec.3, F.exp_parameter_spec.4⟩ ⟨F'.exp_parameter_spec.1, F'.exp_parameter_spec.2, F'.exp_parameter_spec.3, F'.exp_parameter_spec.4⟩ k

variable (F : Com_100 A e g) (F' : Com_100 B e g) {a a' : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ} {φ φ' : TranslatedThresholdFamily A →+ TranslatedThresholdFamily B}

def matrix_represents_threshold_map (φ : TranslatedThresholdFamily A →+ TranslatedThresholdFamily B) (a : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ) : Prop :=
  ∀ q, φ (F.torsion q) = F'.torsion (a.map (↑) *ᵥ q)

private theorem matrix_condition_of_exp_compatibility {T : Matrix _ _ ℂ} (h : T * F.period = F'.period * a.map ((↑) : ℤ → ℂ))
    (k : ∀ P z, WittCoordinateLift.map A e rfl P = F.exp z → WittCoordinateLift.map B e rfl (φ P) = F'.exp (T *ᵥ z)) : matrix_represents_threshold_map F F' φ a :=
  fun q => map_injective_1 (e := e) (by
    rw [k _ _ (F.map_torsion q), F'.map_torsion, mulVec_mulVec, h, ← mulVec_mulVec]
    congr 2
    funext i
    simp [mulVec, dotProduct])

theorem exists_map_of_matrix_correspondence [NumberField K] (h : matrix_correspondence F.complex F'.complex a) :
    ∃ φ, preserves_translated_thresholds_1 φ ∧ matrix_represents_threshold_map F F' φ a := by
  obtain ⟨T, hT⟩ := (matrix_correspondence_iff_intertwining F.flat_graded_frame F'.flat_graded_frame).1 h
  obtain ⟨φ, p, k⟩ := exists_hom_of_period_map F F' (T := T) fun z hz => by
    obtain ⟨m, rfl⟩ := (F.kernel z).1 hz
    refine (F'.kernel _).2 ⟨a *ᵥ m, ?_⟩
    rw [mulVec_mulVec, hT, ← mulVec_mulVec]
    congr 1
    funext i
    simp [mulVec, dotProduct]
  exact ⟨φ, p, matrix_condition_of_exp_compatibility F F' hT k⟩

theorem exists_matrix_correspondence (h : preserves_translated_thresholds_1 φ) : ∃ a, matrix_correspondence F.complex F'.complex a ∧ matrix_represents_threshold_map F F' φ a := by
  obtain ⟨T, k⟩ := projective_matrix_descent F F' h
  choose c hc using fun l : polynomial_map_family_condition g => (F'.kernel _).1 ((k 0 _ ((map_zero _).trans
    ((F.kernel _).2 ⟨Pi.single l 1, rfl⟩).symm)).symm.trans (by rw [map_zero, map_zero]))
  have hT : T * F.period = F'.period * (of fun i l => c l i).map ((↑) : ℤ → ℂ) := by
    ext i l
    simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using congrFun (hc l) i
  exact ⟨_, (matrix_correspondence_iff_intertwining F.flat_graded_frame F'.flat_graded_frame).2 ⟨T, hT⟩, matrix_condition_of_exp_compatibility F F' hT k⟩

theorem exists_torsion_coordinates {P : TranslatedThresholdFamily A} (h : IsOfFinAddOrder P) :
    ∃ (N : ℕ+) (m : polynomial_map_family_condition g → ℤ), F.torsion (fun i => m i / N) = P := by
  obtain ⟨n, n₀, hn⟩ := h.exists_nsmul_eq_zero
  obtain ⟨z, hz⟩ := F.exp_parameter_spec.surj (WittCoordinateLift.map A e rfl P)
  obtain ⟨m, hm⟩ := (F.kernel (n • z)).1 (by rw [map_nsmul, hz, ← map_nsmul, hn, map_zero])
  refine ⟨⟨n, n₀⟩, m, map_injective_1 (e := e) ((F.map_torsion _).trans ((congrArg F.exp ?_).trans hz))⟩
  refine nsmul_right_injective n₀.ne' (Eq.trans ?_ hm.symm)
  beta_reduce
  rw [← mulVec_smul]
  congr 1
  funext i
  simp [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 n₀.ne' : (n : ℂ) ≠ 0)]

variable {F F'}

theorem smul_torsion_equivariance (h : matrix_represents_threshold_map F F' φ a) (h' : matrix_represents_threshold_map F F' φ' a') (s : compatible_group_actions K) :
    mat_104 (F.law s) (F'.law s) a a' ↔ ∀ (N : ℕ+) (m : polynomial_map_family_condition g → ℤ),
      s • φ (F.torsion fun i => m i / N) = φ' (s • F.torsion fun i => m i / N) := by
  have div : ∀ (c : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ) (N : ℚ) (m : polynomial_map_family_condition g → ℤ),
      (c.map ((↑) : ℤ → ℚ) *ᵥ fun i => (m i : ℚ) / N) = fun i => ((c *ᵥ m) i : ℚ) / N := fun c N m => by
    funext i
    simp [mulVec, dotProduct, add_div, Finset.sum_div, mul_div_assoc]
  have cast : ∀ (c : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ) (N : ℕ+) (m : polynomial_map_family_condition g → ℤ), (fun i => ((c *ᵥ m) i : ZMod N)) =
      (c.map ((↑) : ℤ → arithmetic_scheme_data)).map (· N) *ᵥ fun i => (m i : ZMod N) := fun c N m => by
    funext i
    simp [mulVec, dotProduct]
  have mul : ∀ (N : ℕ+) (x y : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) arithmetic_scheme_data), (x * y).map (· N) = x.map (· N) * y.map (· N) :=
    fun N x y => Matrix.map_mul (f := Pi.evalRingHom (fun N : ℕ+ => ZMod N) N)
  have key : ∀ (N : ℕ+) (m : polynomial_map_family_condition g → ℤ), s • φ (F.torsion fun i => m i / N) = φ' (s • F.torsion fun i => m i / N) ↔
      (F'.law s * a.map ((↑) : ℤ → arithmetic_scheme_data)).map (· N) *ᵥ (fun i => (m i : ZMod N)) =
        (a'.map ((↑) : ℤ → arithmetic_scheme_data) * F.law s).map (· N) *ᵥ fun i => (m i : ZMod N) := fun N m => by
    choose n hn using fun i => ZMod.intCast_surjective (((F.law s).map (· N) *ᵥ fun i => (m i : ZMod N)) i)
    rw [(F.exponent_comparison s N m n).2 (funext hn).symm, h, h', div, div, F'.exponent_comparison, cast, cast, funext hn, mul,
      mul, mulVec_mulVec, ← mulVec_mulVec _ _ ((F.law s).map _)]
  simp only [key]
  refine ⟨fun k N m => by rw [show _ = _ from k], fun k => Matrix.ext fun i l => funext fun N => ?_⟩
  simpa [mulVec, dotProduct, Pi.single_apply] using congrFun (k N (Pi.single l 1)) i

private theorem translated_threshold_left_inverse {b : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ} {ψ : TranslatedThresholdFamily B →+ TranslatedThresholdFamily A} (p : preserves_translated_thresholds_1 φ)
    (q : preserves_translated_thresholds_1 ψ) (h : matrix_represents_threshold_map F F' φ a) (k : matrix_represents_threshold_map F' F ψ b) (one : b * a = 1) (P : TranslatedThresholdFamily A) :
    ψ (φ P) = P :=
  DFunLike.congr_fun (eq_of_agree_on_torsion (q.comp p) (PairedCoreHypotheses.commuting_lefschetz_data_id _) fun P t => by
    obtain ⟨N, m, rfl⟩ := F.exists_torsion_coordinates t
    change ψ (φ _) = _
    rw [h, k, mulVec_mulVec, show b.map ((↑) : ℤ → ℚ) * a.map (↑) = (b * a).map (↑) from
      (Matrix.map_mul (f := Int.castRingHom ℚ)).symm, one, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
    rfl) P

end Com_100

open Com_100 in
theorem number_field_matrix_spec : arithmetic_geometry_condition := by
  intro K _ A B e g F F' a linear
  obtain ⟨φ, p, h⟩ := F.exists_map_of_matrix_correspondence F' linear
  refine ⟨fun s => ?_, fun unit fixed => ?_⟩
  · obtain ⟨a', l', h'⟩ := F.exists_matrix_correspondence F' (PairedCoreHypotheses.arithmetic_polynomial_condition_5.commuting_lefschetz_conjugate p s)
    exact ⟨a', l', (smul_torsion_equivariance h h' s).2 fun N m => congrArg (s • φ ·) (inv_smul_smul s _).symm⟩
  obtain ⟨b, right, left⟩ := isUnit_iff_exists.1 unit
  have mul : ∀ x y : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ, x * y = 1 → x.map ((↑) : ℤ → ℝ) * y.map (↑) = 1 := fun x y k =>
    (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans (k ▸ Matrix.map_one _ Int.cast_zero Int.cast_one)
  obtain ⟨ψ, q, k⟩ := F'.exists_map_of_matrix_correspondence F (a := b) (by
    rw [matrix_correspondence, ← Matrix.mul_one (_ * F'.complex), ← mul a b right, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ F'.complex, ← show _ = _ from linear, ← Matrix.mul_assoc, mul b a left, Matrix.one_mul])
  have smul : ∀ (s : compatible_group_actions K) P, φ (s • P) = s • φ P := fun s P => by
    have := eq_of_agree_on_torsion (PairedCoreHypotheses.arithmetic_polynomial_condition_5.commuting_lefschetz_conjugate p s⁻¹) p fun P t => by
      obtain ⟨N, m, rfl⟩ := F.exists_torsion_coordinates t
      change s⁻¹ • φ (s⁻¹⁻¹ • _) = φ _
      rw [inv_inv, ← (smul_torsion_equivariance h h s).1 (fixed s), inv_smul_smul]
    have : s⁻¹ • φ (s⁻¹⁻¹ • P) = φ P := DFunLike.congr_fun this P
    rw [← this, inv_inv, smul_inv_smul]
  have one := translated_threshold_left_inverse p q h k left
  have two := translated_threshold_left_inverse q p k h right
  have is_rat_smul : ∀ (s : compatible_group_actions K) P, ψ (s • P) = s • ψ P := fun s P => by rw [← two P, ← smul, one, one]
  obtain ⟨f, hf⟩ := PairedCoreHypotheses.labelled_configuration_relation.exists_morphism_of_equivariant_abelian_hom (A := commuting_span_involution_bound A) (B := commuting_span_involution_bound B) (φ := φ) ⟨p, smul⟩
  obtain ⟨f', hf'⟩ := PairedCoreHypotheses.labelled_configuration_relation.exists_morphism_of_equivariant_abelian_hom (A := commuting_span_involution_bound B) (B := commuting_span_involution_bound A) (φ := ψ) ⟨q, is_rat_smul⟩
  refine ⟨⟨f, f', PairedCoreHypotheses.labelled_configuration_relation.lift_unique_1 (A := commuting_span_involution_bound A) (B := commuting_span_involution_bound A) fun P => ?_,
    PairedCoreHypotheses.labelled_configuration_relation.lift_unique_1 (A := commuting_span_involution_bound B) (B := commuting_span_involution_bound B) fun P => ?_⟩, φ, hf, h⟩
  · rw [← Category.assoc, ← hf, ← hf', Category.comp_id]
    exact congrArg _ (one P)
  · rw [← Category.assoc, ← hf', ← hf, Category.comp_id]
    exact congrArg _ (two P)

end NumberFieldEmbeddings_1
