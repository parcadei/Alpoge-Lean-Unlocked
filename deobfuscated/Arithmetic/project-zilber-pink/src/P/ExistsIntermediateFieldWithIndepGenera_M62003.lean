import P.TrdegOfIndependentCoordinatePolynomial_M17976
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.number_field_prime_condition_16
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}

def map_mod_principal (K : Type) [Field K] {a b : Type} (X : Matrix a b ℚ) : Matrix a b K := X.map Rat.cast
def frobenius_semilinear_generation (K : Type) [Field K] {a b : Type} (U : Submodule ℚ (Matrix a b ℚ)) : Submodule K (Matrix a b K) :=
  Submodule.span K (map_mod_principal K '' (U : Set (Matrix a b ℚ)))
def unflatten_column {ι ρ R : Type} (Y : Matrix (ι × ρ) Unit R) : Matrix ι ρ R := Matrix.of fun i j => Y (i, j) ()
theorem flatten_unflatten_column {ι ρ R : Type} (Y : Matrix (ι × ρ) Unit R) : valuation_nat_eq_one_of_comap_eq (unflatten_column Y) = Y := rfl
theorem matrix_transform_sub_1 {ι ρ : Type} (X Y : Matrix ι ρ ℂ) : valuation_nat_eq_one_of_comap_eq (X - Y) = valuation_nat_eq_one_of_comap_eq X - valuation_nat_eq_one_of_comap_eq Y := rfl
theorem matrix_transform_smul {ι ρ : Type} (c : ℂ) (X : Matrix ι ρ ℂ) : valuation_nat_eq_one_of_comap_eq (c • X) = c • valuation_nat_eq_one_of_comap_eq X := rfl
theorem map_mod_principal_mul {K : Type} [Field K] [CharZero K] {a b c : Type} [Fintype b] (X : Matrix a b ℚ) (Y : Matrix b c ℚ) :
    map_mod_principal K (X * Y) = map_mod_principal K X * map_mod_principal K Y := Matrix.map_mul (f := Rat.castHom K)
theorem rational_matrix_cast_injective {K : Type} [Field K] [CharZero K] {a b : Type} {X Y : Matrix a b ℚ} (h : map_mod_principal K X = map_mod_principal K Y) : X = Y := by
  ext i j; exact Rat.cast_injective (congrFun (congrFun h i) j)
theorem map_mod_int_cast {a b : Type} (X : Matrix a b ℤ) : map_mod_principal ℂ (X.map Int.cast) = prime_ideal_matrix_lift X := by ext; simp [prime_ideal_matrix_lift, map_mod_principal]
theorem normalized_inverse_const_rational {a b : Type} [Fintype a] [Fintype b] (X : Matrix a b ℚ) : has_normalized_inverse_data fun _ => map_mod_principal ℂ X := by
  obtain ⟨N, hN, m, h⟩ := bounded_ideal_neighborhood_rat_cast fun p : a × b => X p.1 p.2
  exact ⟨N, hN, fun _ => ⟨Matrix.of fun i j => m (i, j), by ext i j; exact (congrFun h (i, j)).symm⟩⟩
theorem has_normalized_inverse_data.exists_intermediate_field_with_indep_generators {a b : Type} {X : ℕ → Matrix a b ℂ} (h : has_normalized_inverse_data X) (K : ℕ) : ∃ Y, X K = map_mod_principal ℂ Y := by
  obtain ⟨D, hD, h⟩ := h
  obtain ⟨Z, e⟩ := h K
  refine ⟨(D : ℚ)⁻¹ • Z.map Int.cast, ?_⟩
  rw [← inv_smul_smul₀ (show (D : ℂ) ≠ 0 by exact_mod_cast hD.ne') (X K), e]; ext; simp [map_mod_principal, prime_ideal_matrix_lift]
def exists_base_coordinates_of_galois_stable_line (π : Matrix (ι × ρ) (ι × ρ) ℚ) : Submodule ℚ (Matrix ι ρ ℚ) where
  carrier := {x | π * valuation_nat_eq_one_of_comap_eq x = valuation_nat_eq_one_of_comap_eq x}
  zero_mem' := Matrix.mul_zero π
  add_mem' h h' := (Matrix.mul_add π _ _).trans (congrArg₂ (· + ·) h h')
  smul_mem' c _ h := (Matrix.mul_smul π c _).trans (congrArg (c • ·) h)
def smooth_mollifier_commutator_deriv_bound {ι ρ R : Type} (π : Matrix (ι × ρ) (ι × ρ) R) (q : ι × ρ) : Matrix ι ρ R := Matrix.of fun i j => π (i, j) q
omit [DecidableEq ι] [DecidableEq ρ] in
theorem coeff_mem_intermediate_field {π : Matrix (ι × ρ) (ι × ρ) ℚ} (h : π * π = π) (q : ι × ρ) : smooth_mollifier_commutator_deriv_bound π q ∈ exists_base_coordinates_of_galois_stable_line π := by
  ext p k; exact congrFun (congrFun h p) q
omit [DecidableEq ι] [DecidableEq ρ] in
theorem mem_monomial_span_iff_exists_polynomial {K : Type} [Field K] [CharZero K] {π : Matrix (ι × ρ) (ι × ρ) ℚ} (h : π * π = π) {X : Matrix ι ρ K} :
    X ∈ frobenius_semilinear_generation K (exists_base_coordinates_of_galois_stable_line π) ↔ map_mod_principal K π * valuation_nat_eq_one_of_comap_eq X = valuation_nat_eq_one_of_comap_eq X := by
  refine ⟨fun hX => ?_, fun e => ?_⟩
  · induction hX using Submodule.span_induction with
    | mem x hx => obtain ⟨y, hy, rfl⟩ := hx; exact (map_mod_principal_mul π (valuation_nat_eq_one_of_comap_eq y)).symm.trans (congrArg (map_mod_principal K) hy)
    | zero => exact Matrix.mul_zero _
    | add x y _ _ a b => exact (Matrix.mul_add _ _ _).trans (congrArg₂ (· + ·) a b)
    | smul c x _ a => exact (Matrix.mul_smul _ c _).trans (congrArg (c • ·) a)
  · have : X = ∑ q : ι × ρ, X q.1 q.2 • map_mod_principal K (smooth_mollifier_commutator_deriv_bound π q) := by
      ext i j; simpa [Matrix.sum_apply, mul_apply, map_mod_principal, smooth_mollifier_commutator_deriv_bound, valuation_nat_eq_one_of_comap_eq, mul_comm] using (congrFun (congrFun e (i, j)) ()).symm
    rw [this]
    exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, coeff_mem_intermediate_field h q, rfl⟩)
def definable_eq (ι ρ : Type) : (ι × ρ → ℚ) ≃ₗ[ℚ] Matrix ι ρ ℚ where
  toFun y := Matrix.of fun i j => y (i, j)
  invFun X p := X p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
theorem finrank_image_eq_trace_of_idempotent {π : Matrix (ι × ρ) (ι × ρ) ℚ} (h : π * π = π) : (Module.finrank ℚ (exists_base_coordinates_of_galois_stable_line π) : ℚ) = π.trace := by
  have : LinearMap.IsProj (exists_base_coordinates_of_galois_stable_line π) ((definable_eq ι ρ).conj (toLin' π)) :=
    ⟨fun x => show π * (π * valuation_nat_eq_one_of_comap_eq x) = π * valuation_nat_eq_one_of_comap_eq x by rw [← Matrix.mul_assoc, h], fun x hx => congrArg unflatten_column hx⟩
  rw [← this.trace, LinearMap.trace_conj', trace_toLin'_eq]
theorem exists_trace_ratio_separator (B : Submodule ℚ (Matrix ι ρ ℚ)) {O : Matrix ι ι ℚ} {ε : ℚ} (hO : Oᵀ = ε • O)
    (nd : ∀ x ∈ B, (∀ y ∈ B, (xᵀ * (O * y)).trace = 0) → x = 0) :
    ∃ π : Matrix (ι × ρ) (ι × ρ) ℚ, π * π = π ∧ πᵀ * norm_sq_mul_pow_le_sum_of_squares ρ O = norm_sq_mul_pow_le_sum_of_squares ρ O * π ∧ B = exists_base_coordinates_of_galois_stable_line π := by
  let β : LinearMap.BilinForm ℚ (Matrix ι ρ ℚ) := LinearMap.mk₂ ℚ (fun x y => (xᵀ * (O * y)).trace)
    (by simp [Matrix.add_mul]) (by simp) (by simp [Matrix.mul_add]) (by simp)
  have cusp_norm_bounds : β.IsRefl := fun x y h => by
    change (yᵀ * (O * x)).trace = 0
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, hO, Matrix.mul_assoc, Matrix.smul_mul,
      Matrix.mul_smul, trace_smul, show (xᵀ * (O * y)).trace = 0 from h, smul_zero]
  have c : IsCompl B (β.orthogonal B) := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint cusp_norm_bounds).2
    (Submodule.disjoint_def.2 fun x a b => nd x a fun y hy => cusp_norm_bounds _ _ (b y hy))
  obtain ⟨f, f1, f2⟩ : ∃ f : Matrix ι ρ ℚ →ₗ[ℚ] Matrix ι ρ ℚ, (∀ x ∈ B, f x = x) ∧ ∀ x ∈ β.orthogonal B, f x = 0 :=
    ⟨LinearMap.ofIsCompl c B.subtype 0, fun x h => LinearMap.ofIsCompl_apply_left c ⟨x, h⟩,
      fun x h => LinearMap.ofIsCompl_apply_right c ⟨x, h⟩⟩
  have map_ring_bifiltration_exp_mul_exp : ∀ x, f x ∈ B ∧ x - f x ∈ β.orthogonal B := fun x => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top ▸ Submodule.mem_top (x := x))
    rw [map_add, f1 a ha, f2 b hb, add_zero, add_sub_cancel_left]; exact ⟨ha, hb⟩
  obtain ⟨π, hπ⟩ : ∃ π : Matrix (ι × ρ) (ι × ρ) ℚ, ∀ x, π * valuation_nat_eq_one_of_comap_eq x = valuation_nat_eq_one_of_comap_eq (f x) :=
    ⟨LinearMap.toMatrix' ((definable_eq ι ρ).symm.conj f), fun x => by
      ext p k; exact congrFun (LinearMap.toMatrix'_mulVec ((definable_eq ι ρ).symm.conj f) ((definable_eq ι ρ).symm x)) p⟩
  have ext : ∀ X Y : Matrix (ι × ρ) (ι × ρ) ℚ, (∀ x y : Matrix ι ρ ℚ, (valuation_nat_eq_one_of_comap_eq x)ᵀ * (X * valuation_nat_eq_one_of_comap_eq y) = (valuation_nat_eq_one_of_comap_eq x)ᵀ * (Y * valuation_nat_eq_one_of_comap_eq y)) →
      X = Y := fun X Y h => by
    ext p q; simpa [mul_apply, valuation_nat_eq_one_of_comap_eq, smooth_mollifier_commutator_deriv_bound, one_apply] using congrFun (congrFun (h (smooth_mollifier_commutator_deriv_bound 1 p) (smooth_mollifier_commutator_deriv_bound 1 q)) ()) ()
  refine ⟨π, ext _ _ fun x y => by rw [Matrix.mul_assoc, hπ, hπ, f1 _ (map_ring_bifiltration_exp_mul_exp y).1], ext _ _ fun x y => ?_,
    Submodule.ext fun x => ⟨fun h => (hπ x).trans (by rw [f1 x h]), fun h => ?_⟩⟩
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ πᵀ, ← transpose_mul, hπ, hπ, mul_vec_flatten, mul_vec_flatten, tensor_coordinate_dot_product, tensor_coordinate_dot_product]
    have a : β _ _ = 0 := (map_ring_bifiltration_exp_mul_exp y).2 _ (map_ring_bifiltration_exp_mul_exp x).1
    have b : β _ _ = 0 := cusp_norm_bounds _ _ ((map_ring_bifiltration_exp_mul_exp x).2 _ (map_ring_bifiltration_exp_mul_exp y).1)
    simp only [map_sub, LinearMap.sub_apply, sub_eq_zero] at a b
    ext; exact a.trans b.symm
  · rw [show x = f x from congrArg unflatten_column (h.symm.trans (hπ x))]; exact (map_ring_bifiltration_exp_mul_exp x).1
theorem weighted_irreducibility_of_entries {a : Type} [Fintype a] {X : ℕ → Matrix a Unit ℂ}
    (h : ∀ q, WeightedIrreducibilityBounds fun K => (Matrix.of fun _ _ => X K q () : Matrix Unit Unit ℂ)) : WeightedIrreducibilityBounds X := fun N hN => by
  choose K₀ h0 h using fun q => h q N hN
  refine ⟨∏ q, K₀ q, Finset.prod_pos fun q _ => h0 q, fun K a b => ?_⟩
  choose Z e using fun q => h q K a ((Finset.dvd_prod_of_mem _ (Finset.mem_univ q)).trans b)
  exact ⟨Matrix.of fun q _ => Z q () (), by ext q k; exact congrFun (congrFun (e q) ()) ()⟩
omit [DecidableEq ι] [DecidableEq ρ] in
theorem trace_skew_difference {O : Matrix ι ι ℂ} (hO : Oᵀ = -O) {μ : Matrix ρ ρ ℂ} (hμ : μ.IsSymm) (x y : Matrix ι ρ ℂ) :
    ((yᵀ * O * x - xᵀ * O * y) * μ).trace = -2 * (xᵀ * (O * (y * μ))).trace := by
  rw [Matrix.sub_mul, trace_sub, ← trace_transpose (yᵀ * O * x * μ), transpose_mul, hμ.eq, trace_mul_comm]
  simp [hO, Matrix.mul_assoc]; ring
def indexed_polynomial_row (Ω : Matrix ι ι ℤ) (c : ℂ) (a : Matrix ι ι ℂ) (v : Matrix ι ρ ℂ) (S : Matrix ρ ρ ℂ) : lie_word_functional_list ι ρ ℂ :=
  fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * com_124 Ω)) 0) (fromBlocks (-c • 1) S 0 (c • 1))
theorem mat_110 {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ scale_eq_1 : (ι → ℂ) → ℂ} (D : ApproximateRootTranslations Ω χ J Θ) (D' : ApproximateRootTranslations Ω χ' J' scale_eq_1)
    (F : ThetaSeparation Ω Θ) (F' : ThetaSeparation Ω scale_eq_1) {v v' : Matrix ι ρ ℝ} {s s' : Matrix ρ ρ ℂ} {U : ℕ → lie_word_functional_list ι ρ ℤ}
    (M : intertwining_condition Ω σ Θ scale_eq_1 (v.map ofReal) (v'.map ofReal) s s' U) (is_semisimple_ad_of_commuting : s.IsSymm) (symm_comp_cancel : s'.IsSymm) (pos : (-(bifiltration_and_deriv_compatibility_of_over Ω * J)).PosDef)
    {B : Submodule ℚ (Matrix ι ρ ℚ)} {L : Submodule ℚ (Matrix ρ ρ ℚ)} {O : Matrix ι ι ℚ} (hO : O = Ω.map Int.cast)
    (hL : ∀ S ∈ L, S.IsSymm) (hB : ∀ x ∈ B, ∀ y ∈ B, yᵀ * O * x - xᵀ * O * y ∈ L) (blo_104 : ∀ b ∈ B, J * map_mod_principal ℝ b ∈ frobenius_semilinear_generation ℝ B)
    (wed_100 : v ∈ frobenius_semilinear_generation ℝ B) (hs : s ∈ frobenius_semilinear_generation ℂ L) : ∃ (b₀ : Matrix ι ρ ℚ) (c₀ : Matrix ρ ρ ℚ) (B' : Submodule ℚ (Matrix ι ρ ℚ))
      (𝒯 : Set (Matrix ι ι ℚ)) (b : ℕ → Matrix ι ρ ℚ) (c : ℕ → Matrix ρ ρ ℚ) (d : ℕ → lie_word_functional_list ι ρ ℤ), c₀.IsSymm ∧
      Module.finrank ℚ B' = Module.finrank ℚ B ∧ (∀ X ∈ 𝒯, J' * map_mod_principal ℝ X = map_mod_principal ℝ X * J') ∧
      (∀ a, (∀ X ∈ 𝒯, a * X = X * a) → ∀ x ∈ B', a * x ∈ B') ∧ (∀ x ∈ B', ∀ y ∈ B', yᵀ * O * x - xᵀ * O * y ∈ L) ∧
      v' + map_mod_principal ℝ b₀ ∈ frobenius_semilinear_generation ℝ B' ∧ s' + (map_mod_principal ℂ c₀ + (2 : ℂ)⁻¹ • ((v'.map ofReal)ᵀ * com_124 Ω * map_mod_principal ℂ b₀ -
        (map_mod_principal ℂ b₀)ᵀ * com_124 Ω * v'.map ofReal)) ∈ frobenius_semilinear_generation ℂ L ∧ (∀ K, b K ∈ B' ∧ c K ∈ L) ∧ (has_normalized_inverse_data fun K => map_mod_principal ℂ (b K)) ∧
      (has_normalized_inverse_data fun K => map_mod_principal ℂ (c K)) ∧
      (WeightedIrreducibilityBounds fun K => assemble_complex_blocks Ω 1 (map_mod_principal ℂ b₀) (map_mod_principal ℂ c₀) * com_124 (U K) - assemble_complex_blocks Ω 1 (map_mod_principal ℂ (b K)) (map_mod_principal ℂ (c K)) * com_124 (d K)) ∧
      ∀ x ∈ B, ∃ (x' : ℕ → Matrix ι ρ ℚ) (k : ℕ → ℤ), (∀ K, x' K ∈ B') ∧ (has_normalized_inverse_data fun K => map_mod_principal ℂ (x' K)) ∧
        ∀ (t : ℂ) a (a' : ℕ → Matrix ι ι ℂ) S, (WeightedIrreducibilityBounds fun K => com_124 (U K).toBlocks₁₁ * a - a' K * com_124 (U K).toBlocks₁₁) →
          WeightedIrreducibilityBounds fun K => com_124 (d K) * indexed_polynomial_row Ω t a (map_mod_principal ℂ x) S - indexed_polynomial_row Ω t (a' K) (map_mod_principal ℂ (x' K)) ((k K : ℂ) • S) * com_124 (d K) := by
  have map_mem_valuation_subring_of_mem : map_mod_principal ℂ O = com_124 Ω := hO ▸ map_mod_int_cast Ω
  have h_loc_9793 : map_mod_principal ℝ O = bifiltration_and_deriv_compatibility_of_over Ω := by rw [hO]; ext; simp [map_mod_principal, lift_integer_matrix_apply]
  have scheme_over_field : (com_124 Ω)ᵀ = -com_124 Ω := by rw [← complexify_transpose_1, D.form.ad_kernel_stable, map_neg]
  have complex_function_subalgebra : norm_sq_mul_pow_le_sum_of_squares ρ (com_124 Ω) * norm_sq_mul_pow_le_sum_of_squares ρ (com_124 Ω) = -1 := by rw [normalized_inverse_data_mul_2, ← map_mul, D.form.sq, map_neg, map_one, block_embedding_neg_one]
  have can : ∀ X Y : Matrix (ι × ρ) (ι × ρ) ℂ, norm_sq_mul_pow_le_sum_of_squares ρ (com_124 Ω) * X = norm_sq_mul_pow_le_sum_of_squares ρ (com_124 Ω) * Y → X = Y := fun X Y h => by
    simpa [← mul_assoc, complex_function_subalgebra] using congrArg (norm_sq_mul_pow_le_sum_of_squares ρ (com_124 Ω) * ·) h
  have valuation_exponent_laws : ∀ {π : Matrix (ι × ρ) (ι × ρ) ℚ} {X : Matrix ι ρ ℝ}, map_mod_principal ℝ π * valuation_nat_eq_one_of_comap_eq X = valuation_nat_eq_one_of_comap_eq X ↔
      map_mod_principal ℂ π * valuation_nat_eq_one_of_comap_eq (X.map ofReal) = valuation_nat_eq_one_of_comap_eq (X.map ofReal) := by
    simp [← Matrix.ext_iff, mul_apply, map_mod_principal, valuation_nat_eq_one_of_comap_eq, ← ofReal_inj]
  have finite_type_of_open_fiber_point : ∀ {a : Type} [Fintype a] {π : Matrix (a × ρ) (a × ρ) ℚ} {x : Matrix a ρ ℚ}, x ∈ exists_base_coordinates_of_galois_stable_line π ↔
      map_mod_principal ℂ π * valuation_nat_eq_one_of_comap_eq (map_mod_principal ℂ x) = valuation_nat_eq_one_of_comap_eq (map_mod_principal ℂ x) := fun {_ _ π x} =>
    ⟨fun h => (map_mod_principal_mul π (valuation_nat_eq_one_of_comap_eq x)).symm.trans (congrArg (map_mod_principal ℂ) h), fun h => rational_matrix_cast_injective ((map_mod_principal_mul π (valuation_nat_eq_one_of_comap_eq x)).trans h)⟩
  have rational_matrix_bound_of_similitude : ∀ x y : Matrix ι ρ ℚ, map_mod_principal ℂ (yᵀ * O * x - xᵀ * O * y) =
      (map_mod_principal ℂ y)ᵀ * com_124 Ω * map_mod_principal ℂ x - (map_mod_principal ℂ x)ᵀ * com_124 Ω * map_mod_principal ℂ y := fun x y => by rw [← map_mem_valuation_subring_of_mem]; ext; simp [map_mod_principal, mul_apply]
  obtain ⟨π, p1, p2, rfl⟩ := exists_trace_ratio_separator B (O := O) (ε := -1) (by rw [hO, ← transpose_map, D.form.ad_kernel_stable]; ext; simp)
    fun x hx h => by
      have h1 : ∀ Y ∈ frobenius_semilinear_generation ℝ B, ((map_mod_principal ℝ x)ᵀ * (bifiltration_and_deriv_compatibility_of_over Ω * Y)).trace = 0 := fun Y hY => by
        induction hY using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨y, hy, rfl⟩ := hy
          simpa [← h_loc_9793, trace, mul_apply, map_mod_principal] using congrArg (Rat.cast : ℚ → ℝ) (h y hy)
        | zero => simp
        | add x y _ _ a b => simp [Matrix.mul_add, a, b]
        | smul c x _ a => simp [a]
      have h2 := (pos.posSemidef.conjTranspose_mul_mul_same (map_mod_principal ℝ x)).trace_eq_zero_iff.1 (by
        simpa [Matrix.mul_assoc] using h1 _ (blo_104 x hx))
      ext i j
      by_contra h0
      refine (pos.dotProduct_mulVec_pos (x := (map_mod_principal ℝ x).col j) fun e => h0 (by simpa [map_mod_principal] using congrFun e i)).ne' ?_
      rw [Matrix.mul_assoc] at h2; exact congrFun (congrFun h2 j) j
  obtain ⟨p, bracket_quadratic_form_le, -, rfl⟩ := exists_trace_ratio_separator L (O := 1) (ε := 1) (by simp) fun x hx h =>
    trace_conjTranspose_mul_self_eq_zero_iff.1 (by simpa using h x hx)
  have evr_100 : ∀ {a : Type} [Fintype a] [DecidableEq a], has_normalized_inverse_data fun _ : ℕ => (1 : Matrix a a ℂ) := by
    intro a _ _; simpa using normalized_inverse_complexify fun _ => (1 : Matrix a a ℤ)
  obtain ⟨n, hn, int_109⟩ := evr_100.fg_adjoin_and_is_transcendence_basis (normalized_inverse_const_rational p)
  obtain ⟨Z, int_109⟩ := int_109 0
  let μ : ρ × ρ → Matrix ρ ρ ℤ := fun q => smooth_mollifier_commutator_deriv_bound Zᵀ q + (smooth_mollifier_commutator_deriv_bound Zᵀ q)ᵀ
  have μs : ∀ q, (μ q).IsSymm := fun q => isSymm_add_transpose_self _
  have μ1 : ∀ q (X : Matrix ρ ρ ℂ), (X * prime_ideal_matrix_lift (μ q)).trace = n * ((1 - map_mod_principal ℂ p) * valuation_nat_eq_one_of_comap_eq (X + Xᵀ) : Matrix _ Unit ℂ) q () :=
    fun q X => by
      rw [← smul_eq_mul (n : ℂ), ← Matrix.smul_apply, ← Matrix.smul_mul, show (n : ℂ) • (1 - map_mod_principal ℂ p) = prime_ideal_matrix_lift Z from int_109]
      simp only [μ, smooth_mollifier_commutator_deriv_bound, prime_ideal_matrix_lift, valuation_nat_eq_one_of_comap_eq, trace, diag_apply, mul_apply, map_apply, of_apply, Matrix.add_apply, transpose_apply,
        Fintype.sum_prod_type, Int.cast_add, mul_add, add_mul, Finset.sum_add_distrib, mul_comm (X _ _)]
      rw [add_comm, Finset.sum_comm (f := fun i j => (Z q (i, j) : ℂ) * X j i)]
  have n0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have μ2 : ∀ {X : Matrix ρ ρ ℂ}, X.IsSymm → ((∀ q, (X * prime_ideal_matrix_lift (μ q)).trace = 0) ↔ map_mod_principal ℂ p * valuation_nat_eq_one_of_comap_eq X = valuation_nat_eq_one_of_comap_eq X) := fun {X} h => by
    simp only [μ1, h.eq, mul_eq_zero_iff_left n0, show valuation_nat_eq_one_of_comap_eq (X + X) = valuation_nat_eq_one_of_comap_eq X + valuation_nat_eq_one_of_comap_eq X from rfl, Matrix.mul_add, Matrix.add_apply,
      add_self_eq_zero, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, sub_eq_zero]
    exact ⟨fun h => by ext q k; exact (h q).symm, fun h q => by rw [h]⟩
  have exists_subst_hom_preserving_constant : ∀ x y : Matrix ι ρ ℂ, (yᵀ * com_124 Ω * x - xᵀ * com_124 Ω * y).IsSymm := fun x y => by
    simp [IsSymm, scheme_over_field, Matrix.mul_assoc, sub_eq_add_neg, add_comm]
  have hypersurface_presentation_inr : ∀ (x y : Matrix ι ρ ℂ) (ν : Matrix ρ ρ ℂ), (xᵀ * (com_124 Ω * (y * ν))).trace =
      ((valuation_nat_eq_one_of_comap_eq x)ᵀ * (norm_sq_mul_pow_le_sum_of_squares ρ (com_124 Ω) * (repeated_block_matrix ι ν * valuation_nat_eq_one_of_comap_eq y)) : Matrix Unit Unit ℂ) () () := fun x y ν => by
    rw [← vectorize_mul_eq_block_mul, mul_vec_flatten, tensor_coordinate_dot_product]; rfl
  have BinaryPolynomial_1 : (map_mod_principal ℂ π)ᵀ * norm_sq_mul_pow_le_sum_of_squares ρ (com_124 Ω) = norm_sq_mul_pow_le_sum_of_squares ρ (com_124 Ω) * map_mod_principal ℂ π := by
    have := congrArg (map_mod_principal ℂ) p2
    rwa [map_mod_principal_mul, map_mod_principal_mul, show map_mod_principal ℂ (norm_sq_mul_pow_le_sum_of_squares ρ O) = norm_sq_mul_pow_le_sum_of_squares ρ (map_mod_principal ℂ O) from normalized_inverse_map (Rat.castHom ℂ) O, map_mem_valuation_subring_of_mem] at this
  obtain ⟨κ, V⟩ := M.am.val
  obtain ⟨v₁, h₁, l₁⟩ := M.period_embedding_of_projective_criterion D' V
  obtain ⟨π', b₀, h_loc_22478, map_polynomial_family_comp, r1, r2, add_le_mul_add_div, e, mul_pow_add_sq_le, hb, ε, H⟩ := root_translation_matrix_compatibility D D' ⟨⟨_, _, D⟩, ⟨_, _, D'⟩, h₁, v₁, F, F'⟩ l₁
    (fun _ _ => ofReal_im _) (fun _ _ => ofReal_im _) (normalized_inverse_const_rational π) (by rw [← map_mod_principal_mul, p1]) BinaryPolynomial_1 (by
      have a : map_mod_principal ℂ π * (norm_sq_mul_pow_le_sum_of_squares ρ (exists_nonzero_twisted_power_sum J) * map_mod_principal ℂ π) = norm_sq_mul_pow_le_sum_of_squares ρ (exists_nonzero_twisted_power_sum J) * map_mod_principal ℂ π := by
        ext x y
        have := valuation_exponent_laws.1 ((mem_monomial_span_iff_exists_polynomial p1).1 (blo_104 _ (coeff_mem_intermediate_field p1 y)))
        rw [show (J * map_mod_principal ℝ (smooth_mollifier_commutator_deriv_bound π y)).map ofReal = exists_nonzero_twisted_power_sum J * smooth_mollifier_commutator_deriv_bound (map_mod_principal ℂ π) y by ext; simp [mul_apply, map_mod_principal, smooth_mollifier_commutator_deriv_bound, matrix_entry_apply],
          ← mul_vec_flatten] at this
        exact congrFun (congrFun this x) ()
      have b : (norm_sq_mul_pow_le_sum_of_squares ρ (exists_nonzero_twisted_power_sum J))ᵀ * norm_sq_mul_pow_le_sum_of_squares ρ (com_124 Ω) = -(norm_sq_mul_pow_le_sum_of_squares ρ (com_124 Ω) * norm_sq_mul_pow_le_sum_of_squares ρ (exists_nonzero_twisted_power_sum J)) := by
        simpa only [map_add, map_mul, twisted_matrix_transpose, transform_eq_complexification, transform_norm_commute, matrix_transform_commutes, map_zero, add_eq_zero_iff_eq_neg] using
          congrArg exists_nonzero_twisted_power_sum (D.pow (ρ := ρ)).sp
      have c := congrArg (fun X => Xᵀ * norm_sq_mul_pow_le_sum_of_squares ρ (com_124 Ω)) a
      simp only [transpose_mul, mul_assoc, BinaryPolynomial_1, b] at c
      rw [← mul_assoc _ (norm_sq_mul_pow_le_sum_of_squares ρ (com_124 Ω)), b, neg_mul, mul_neg, mul_neg, neg_inj, mul_assoc, ← mul_assoc, ← mul_assoc _ (norm_sq_mul_pow_le_sum_of_squares _ _),
        BinaryPolynomial_1, mul_assoc, mul_assoc, a, ← mul_assoc (map_mod_principal ℂ π)ᵀ, BinaryPolynomial_1, mul_assoc _ (map_mod_principal ℂ π)] at c
      exact (can _ _ c).symm) (valuation_exponent_laws.1 ((mem_monomial_span_iff_exists_polynomial p1).1 wed_100))
  replace H := fun q => H (μ q) (μs q) (can _ _ (by
      rw [← mul_assoc, ← mul_assoc, ← BinaryPolynomial_1, mul_assoc, mul_assoc, mul_zero]
      ext x y
      have := (μ2 (exists_subst_hom_preserving_constant _ _)).2 (rational_matrix_bound_of_similitude _ _ ▸ finite_type_of_open_fiber_point.1 (hB _ (coeff_mem_intermediate_field p1 x) _ (coeff_mem_intermediate_field p1 y))) q
      rw [trace_skew_difference scheme_over_field (μ := prime_ideal_matrix_lift (μ q)) ((μs q).map _), mul_eq_zero_iff_left (by norm_num), hypersurface_presentation_inr] at this
      exact this)) ((μ2 is_semisimple_ad_of_commuting).2 ((mem_monomial_span_iff_exists_polynomial bracket_quadratic_form_le).1 hs) q)
  obtain ⟨π', rfl⟩ := h_loc_22478.exists_intermediate_field_with_indep_generators 0
  obtain ⟨b₀, hb₀⟩ := map_polynomial_family_comp.exi_106.exists_intermediate_field_with_indep_generators 0
  obtain rfl := neg_eq_iff_eq_neg.1 hb₀
  have h_loc_1158 : π' * π' = π' := rational_matrix_cast_injective ((map_mod_principal_mul _ _).trans r1)
  have h_loc_6458 : map_mod_principal ℂ p * map_mod_principal ℂ p = map_mod_principal ℂ p := by rw [← map_mod_principal_mul, bracket_quadratic_form_le]
  choose! k hk using fun K (hK : 0 < K) => automorphism_preserves_roots σ hK
  obtain ⟨n₁, e₄, f₁⟩ := M.cont_diff_at_smul_fderiv_apply D.form hk
  have unit_subspace := normalized_inverse_complexify fun _ => Ω
  have bu := normalized_inverse_complexify fun K => (U K).toBlocks₁₁
  have variable_degree_and_coeff_sum_le := integer_matrix_lift_condition fun K => index_matrix (U K)
  have bounded_constant := integer_matrix_lift_condition fun K => analytic_index_matrix (U K)
  have exi_122 := normalized_inverse_const_rational b₀
  have h_loc_1494 : ∀ {a : Type} {X : ℕ → Matrix a ρ ℂ}, has_normalized_inverse_data X → has_normalized_inverse_data fun K => valuation_nat_eq_one_of_comap_eq (X K) := fun h =>
    h.cont_diff_at_smul_fderiv_apply (fun (p : _ × ρ) (_ : Unit) => p.1) fun p _ => p.2
  have h_loc_4264 : ∀ {a : Type} {X : ℕ → Matrix (a × ρ) Unit ℂ}, has_normalized_inverse_data X → has_normalized_inverse_data fun K => unflatten_column (X K) := fun h =>
    h.cont_diff_at_smul_fderiv_apply (fun i j => (i, j)) fun _ _ => ()
  have h_loc_17332 : ∀ {a : Type} {X : ℕ → Matrix a ρ ℂ}, (WeightedIrreducibilityBounds fun K => valuation_nat_eq_one_of_comap_eq (X K)) → WeightedIrreducibilityBounds X := fun h =>
    h.cont_diff_at_smul_fderiv_apply (fun i j => (i, j)) fun _ _ => ()
  have h_loc_9217 := ((bounded_constant.add bounded_constant.T).add (((variable_degree_and_coeff_sum_le.T.mul unit_subspace).mul exi_122).fg_adjoin_and_is_transcendence_basis ((exi_122.T.mul unit_subspace).mul variable_degree_and_coeff_sum_le))).hol_100 two_pos
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = s' + (2 : ℂ)⁻¹ • ((v'.map ofReal)ᵀ * com_124 Ω * map_mod_principal ℂ b₀ - (map_mod_principal ℂ b₀)ᵀ * com_124 Ω * v'.map ofReal) :=
    ⟨_, rfl⟩
  have h_loc_15660 : WeightedIrreducibilityBounds fun K => (1 - map_mod_principal ℂ p) * valuation_nat_eq_one_of_comap_eq s₁ - (1 - map_mod_principal ℂ p) * valuation_nat_eq_one_of_comap_eq (((2 : ℕ) : ℂ)⁻¹ • (prime_ideal_matrix_lift (analytic_index_matrix (U K)) + (prime_ideal_matrix_lift (analytic_index_matrix (U K)))ᵀ +
      ((prime_ideal_matrix_lift (index_matrix (U K)))ᵀ * com_124 Ω * map_mod_principal ℂ b₀ - (map_mod_principal ℂ b₀)ᵀ * com_124 Ω * prime_ideal_matrix_lift (index_matrix (U K))))) :=
    weighted_irreducibility_of_entries fun q => (((H q).2.hol_100 hn).hol_100 two_pos).congr fun K _ => by
      ext
      simp only [trdeg_of_surjective_eval_with_relation, of_apply, Matrix.smul_apply, μ1, smul_eq_mul, inv_mul_cancel_left₀ n0]
      rw [← smul_eq_mul, ← Matrix.smul_apply, ← Matrix.mul_smul, ← Matrix.mul_sub, ← matrix_transform_sub_1, ← matrix_transform_smul]
      refine congrArg (fun X => ((1 - map_mod_principal ℂ p) * valuation_nat_eq_one_of_comap_eq X : Matrix _ Unit ℂ) q ()) ?_
      simp only [hs₁, transpose_add, transpose_sub, transpose_mul, transpose_neg, transpose_transpose, scheme_over_field, symm_comp_cancel.eq,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, Nat.cast_ofNat]
      module
  obtain ⟨c₀, hc₀⟩ := (h_loc_4264 (normalized_inverse_const_of_sub h_loc_15660 ((evr_100.fg_adjoin_and_is_transcendence_basis (normalized_inverse_const_rational p)).mul (h_loc_1494 h_loc_9217))).exi_106).exists_intermediate_field_with_indep_generators 0
  replace hc₀ : valuation_nat_eq_one_of_comap_eq (map_mod_principal ℂ c₀) = -((1 - map_mod_principal ℂ p) * valuation_nat_eq_one_of_comap_eq s₁) := (congrArg valuation_nat_eq_one_of_comap_eq hc₀).symm
  have m1 : s₁ + map_mod_principal ℂ c₀ ∈ frobenius_semilinear_generation ℂ (exists_base_coordinates_of_galois_stable_line p) := (mem_monomial_span_iff_exists_polynomial bracket_quadratic_form_le).2 (by
    rw [show valuation_nat_eq_one_of_comap_eq (s₁ + map_mod_principal ℂ c₀) = valuation_nat_eq_one_of_comap_eq s₁ + valuation_nat_eq_one_of_comap_eq (map_mod_principal ℂ c₀) from rfl, hc₀]
    simp [Matrix.sub_mul, ← Matrix.mul_assoc, h_loc_6458])
  have mixed_anticommutator := h_loc_4264 (h_loc_22478.mul (h_loc_1494 variable_degree_and_coeff_sum_le))
  have h_loc_19123 := h_loc_4264 ((normalized_inverse_const_rational p).mul (h_loc_1494 h_loc_9217))
  choose b hb' using mixed_anticommutator.exists_intermediate_field_with_indep_generators
  choose c hc' using h_loc_19123.exists_intermediate_field_with_indep_generators
  have ε' : WeightedIrreducibilityBounds fun K => prime_ideal_matrix_lift (index_matrix (U K)) + map_mod_principal ℂ b₀ - map_mod_principal ℂ (b K) := h_loc_17332 (ε.exi_106.congr fun K _ => by
    rw [← hb']; ext; simp [valuation_nat_eq_one_of_comap_eq, unflatten_column, Matrix.sub_mul]; ring)
  have h_loc_22360 := h_loc_17332 (X := fun K => ((2 : ℕ) : ℂ)⁻¹ • (prime_ideal_matrix_lift (analytic_index_matrix (U K)) + (prime_ideal_matrix_lift (analytic_index_matrix (U K)))ᵀ +
      ((prime_ideal_matrix_lift (index_matrix (U K)))ᵀ * com_124 Ω * map_mod_principal ℂ b₀ - (map_mod_principal ℂ b₀)ᵀ * com_124 Ω * prime_ideal_matrix_lift (index_matrix (U K)))) + map_mod_principal ℂ c₀ - map_mod_principal ℂ (c K)) (h_loc_15660.exi_106.congr fun K _ => by
    rw [← hc', neg_sub, sub_eq_add_neg _ (_ * valuation_nat_eq_one_of_comap_eq s₁), ← hc₀, Matrix.sub_mul, Matrix.one_mul, sub_add_eq_add_sub]; rfl)
  have dyadic_quadratic_valuation_bound : ∀ K, com_124 (block_matrix_data (U K).toBlocks₁₁ (0 : Matrix ι ρ ℤ) 0 (k K) 0) = block_matrix_data (com_124 (U K).toBlocks₁₁) 0 0 (k K : ℂ) 0 :=
    fun K => by ext (i | i | i) (j | j | j) <;> simp [block_matrix_data, complexify_quadratic_matrix_apply, one_apply, -zsmul_eq_mul, smul_one_eq_diagonal, diagonal_apply]
  have s0 : ∀ {a : Type} (X : ℕ → Matrix a a ℂ), WeightedIrreducibilityBounds fun K => X K - X K := fun X N _ =>
    ⟨1, one_pos, fun K _ _ => ⟨0, by ext; simp [prime_ideal_matrix_lift]⟩⟩
  simp only [hb', hc'] at mixed_anticommutator h_loc_19123
  refine ⟨b₀, c₀, exists_base_coordinates_of_galois_stable_line π', Set.range fun j : ρ × ρ => Matrix.of fun i i' => π' (i, j.1) (i', j.2), b, c,
    fun K => block_matrix_data (U K).toBlocks₁₁ 0 0 (k K) 0, rational_matrix_cast_injective (K := ℂ) ?_, ?_, ?_, fun a h x hx => ?_, fun x hx y hy => ?_,
    (mem_monomial_span_iff_exists_polynomial h_loc_1158).2 (valuation_exponent_laws.2 ?_), by rwa [hs₁, add_assoc, add_comm (_ • _)] at m1,
    fun K => ⟨finite_type_of_open_fiber_point.2 (by rw [← hb', flatten_unflatten_column, ← Matrix.mul_assoc, r1]), finite_type_of_open_fiber_point.2 (by rw [← hc', flatten_unflatten_column, ← Matrix.mul_assoc, h_loc_6458])⟩,
    mixed_anticommutator, h_loc_19123, (((normalized_inverse_of_complex_blocks evr_100 exi_122 (normalized_inverse_const_rational c₀)).mul_mem_ideal_smul_subalgebra n₁).add (block_matrix_difference_bounds (k := fun K => k K) (s0 _) (ε'.congr fun K _ => ?_)
      (((ε'.T.mul unit_subspace).mul bu).exi_106.congr fun K _ => ?_) ((h_loc_22360.add (((f₁.fg_adjoin_and_is_transcendence_basis ((ε'.T.mul unit_subspace).mul (variable_degree_and_coeff_sum_le.add exi_122))).fg_adjoin_and_is_transcendence_basis
        ((mixed_anticommutator.T.mul unit_subspace).mul_mem_ideal_smul_subalgebra ε')).hol_100 two_pos)).congr fun K _ => ?_))).congr fun K _ => by
      rw [mul_sub, dyadic_quadratic_valuation_bound, assemble_complex_blocks, assemble_complex_blocks, block_matrix_mul, block_matrix_mul, one_mul (k K : ℂ), sub_add_sub_cancel], fun x hx => ?_⟩
  · have : ∀ X ∈ frobenius_semilinear_generation ℂ (exists_base_coordinates_of_galois_stable_line p), X.IsSymm := fun X hX => by
      induction hX using Submodule.span_induction with
      | mem y hy => obtain ⟨y, hy, rfl⟩ := hy; exact (hL y hy).map _
      | zero => exact isSymm_zero
      | add x y _ _ a b => exact a.add b
      | smul c x _ a => exact a.smul c
    have := (this _ m1).sub (hs₁ ▸ symm_comp_cancel.add ((exists_subst_hom_preserving_constant _ _).smul _) : s₁.IsSymm)
    rwa [add_sub_cancel_left] at this
  · refine Nat.cast_injective (R := ℚ) ?_
    rw [finrank_image_eq_trace_of_idempotent h_loc_1158, finrank_image_eq_trace_of_idempotent p1]
    exact Rat.cast_injective (α := ℂ) (by simpa [trace, map_mod_principal] using mul_pow_add_sq_le)
  · rintro _ ⟨j, rfl⟩
    ext i i'
    simpa [mul_apply, norm_sq_mul_pow_le_sum_of_squares, blockDiagonal_apply, Fintype.sum_prod_type, map_mod_principal, matrix_entry_apply, ← ofReal_inj] using
      (congrFun (congrFun add_le_mul_add_div (i, j.1)) (i', j.2)).symm
  · have : π' * norm_sq_mul_pow_le_sum_of_squares ρ a = norm_sq_mul_pow_le_sum_of_squares ρ a * π' := by
      ext ⟨i, j⟩ ⟨i', j'⟩
      simpa [mul_apply, norm_sq_mul_pow_le_sum_of_squares, blockDiagonal_apply, Fintype.sum_prod_type] using
        (congrFun (congrFun (h _ ⟨(j, j'), rfl⟩) i) i').symm
    change π' * valuation_nat_eq_one_of_comap_eq _ = valuation_nat_eq_one_of_comap_eq _
    rw [← mul_vec_flatten, ← Matrix.mul_assoc, this, Matrix.mul_assoc, show π' * valuation_nat_eq_one_of_comap_eq x = valuation_nat_eq_one_of_comap_eq x from hx]
  · rw [finite_type_of_open_fiber_point, rational_matrix_bound_of_similitude, ← μ2 (exists_subst_hom_preserving_constant _ _)]
    intro q
    rw [trace_skew_difference scheme_over_field (μ := prime_ideal_matrix_lift (μ q)) ((μs q).map _), hypersurface_presentation_inr, ← finite_type_of_open_fiber_point.1 hx, ← finite_type_of_open_fiber_point.1 hy, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (map_mod_principal ℂ π')ᵀ, r2,
      Matrix.mul_assoc, ← Matrix.mul_assoc (map_mod_principal ℂ π'), ← Matrix.mul_assoc (_ * _) (map_mod_principal ℂ π'), (H q).1]
    simp
  · rw [show valuation_nat_eq_one_of_comap_eq ((v' + map_mod_principal ℝ b₀).map ofReal) = valuation_nat_eq_one_of_comap_eq (v'.map ofReal) - valuation_nat_eq_one_of_comap_eq (-map_mod_principal ℂ b₀) by ext; simp [valuation_nat_eq_one_of_comap_eq, map_mod_principal], hb]
    simp [Matrix.sub_mul, ← Matrix.mul_assoc, r1]
  · simp
  · simp only [transpose_add, transpose_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_one]
    module
  · simp only [transpose_add, transpose_sub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.neg_mul, Matrix.mul_one, Matrix.mul_zero, Nat.cast_ofNat]
    module
  · have uniform_arithmetic_bounds := h_loc_4264 (h_loc_22478.mul (h_loc_1494 (bu.mul (normalized_inverse_const_rational x))))
    choose x' hx' using uniform_arithmetic_bounds.exists_intermediate_field_with_indep_generators
    have ex : WeightedIrreducibilityBounds fun K => com_124 (U K).toBlocks₁₁ * map_mod_principal ℂ x - map_mod_principal ℂ (x' K) := h_loc_17332 ((e.mul (h_loc_1494 (normalized_inverse_const_rational x))).congr fun K _ => by
      rw [← hx', Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, finite_type_of_open_fiber_point.1 hx, mul_vec_flatten]; rfl)
    refine ⟨x', k, fun K => finite_type_of_open_fiber_point.2 (by rw [← hx', flatten_unflatten_column, ← Matrix.mul_assoc, r1]), by simpa only [hx'] using uniform_arithmetic_bounds,
      fun t a a' S h => (block_matrix_difference_bounds (k := fun _ => 0) (q := fun K => (k K : ℂ) • -((map_mod_principal ℂ x)ᵀ * com_124 Ω))
        (q' := fun K => -((map_mod_principal ℂ (x' K))ᵀ * com_124 Ω) * com_124 (U K).toBlocks₁₁) h ex ((((normalized_inverse_const_rational x).T.mul_mem_ideal_smul_subalgebra e₄).fg_adjoin_and_is_transcendence_basis
          ((ex.T.mul unit_subspace).mul bu)).congr fun K _ => ?_) (s0 fun _ => 0)).congr fun K _ => ?_⟩
    · simp only [transpose_sub, transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_smul,
        Matrix.mul_assoc]
      module
    · rw [dyadic_quadratic_valuation_bound, indexed_polynomial_row, indexed_polynomial_row]
      generalize -((map_mod_principal ℂ x)ᵀ * com_124 Ω) = q
      generalize -((map_mod_principal ℂ (x' K))ᵀ * com_124 Ω) = q'
      ext (i | i | i) (j | j | j) <;> simp [block_matrix_data, mul_apply, one_apply, mul_comm]

end SiegelGeometry.number_field_prime_condition_16
