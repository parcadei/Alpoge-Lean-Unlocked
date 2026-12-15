import P.NormSqMulPowLeSumOfSquares_M62421
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.period_coordinate_list
open Matrix Complex SiegelGeometry Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open scoped Kronecker
variable {k m n : Type}

abbrev rational_box_approximation_of_definable_1 (K : Type) [Ring K] (B : Matrix m n ℤ) : Matrix m n K := B.map (Int.cast : ℤ → K)
def rational_matrix_size_bound (X : ℕ) (A : Matrix m n ℚ) : Prop := ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ X) ∧ B.map (Int.cast : ℤ → ℚ) = A
theorem matrix_extension_mul (K : Type) [Ring K] [Fintype m] (A : Matrix k m ℤ) (B : Matrix m n ℤ) :
    rational_box_approximation_of_definable_1 K (A * B) = rational_box_approximation_of_definable_1 K A * rational_box_approximation_of_definable_1 K B := Matrix.map_mul (f := Int.castRingHom K)
def int_matrix_cast (K : Type) [Ring K] : Matrix m n ℤ →ₗ[ℤ] Matrix m n K := (Int.castAddHom K).toIntLinearMap.mapMatrix
theorem map_rational_box (K : Type) [Field K] (B : Matrix m n ℤ) : (rational_box_approximation_of_definable_1 ℚ B).map (Rat.cast : ℚ → K) = rational_box_approximation_of_definable_1 K B := by
  ext i j
  exact Rat.cast_intCast _
theorem bounded_matrix_iff {X : ℕ} {A : Matrix m n ℚ} : rational_matrix_size_bound X A ↔ ∀ i j, ∃ z : ℤ, |z| ≤ X ∧ (z : ℚ) = A i j := by
  refine ⟨fun ⟨B, h1, h2⟩ i j => ⟨B i j, h1 i j, congrFun (congrFun h2 i) j⟩, fun h => ?_⟩
  choose z h1 h2 using h
  exact ⟨of z, h1, Matrix.ext h2⟩
section
variable {X Y : ℕ} {A B : Matrix m n ℚ}
theorem rational_matrix_size_bound.mono (h : rational_matrix_size_bound X A) (hX : X ≤ Y) : rational_matrix_size_bound Y A :=
  h.imp fun _ h => ⟨fun i j => (h.1 i j).trans (by exact_mod_cast hX), h.2⟩
theorem rational_matrix_size_bound.add : rational_matrix_size_bound X A → rational_matrix_size_bound Y B → rational_matrix_size_bound (X + Y) (A + B) := by
  rintro ⟨A, h, rfl⟩ ⟨B, h', rfl⟩
  exact ⟨A + B, fun i j => (abs_add_le _ _).trans (by push_cast; exact add_le_add (h i j) (h' i j)), (int_matrix_cast ℚ).map_add _ _⟩
theorem rational_matrix_size_bound.exi_106 : rational_matrix_size_bound X A → rational_matrix_size_bound X (-A) := by
  rintro ⟨A, h, rfl⟩
  exact ⟨-A, fun i j => (abs_neg _).trans_le (h i j), (int_matrix_cast ℚ).map_neg _⟩
theorem rational_matrix_size_bound.fg_adjoin_and_is_transcendence_basis (h : rational_matrix_size_bound X A) (h' : rational_matrix_size_bound Y B) : rational_matrix_size_bound (X + Y) (A - B) := sub_eq_add_neg A B ▸ h.add h'.exi_106
theorem rational_matrix_size_bound.trdeg_of_independent_coordinate_polynomials : rational_matrix_size_bound X A → rational_matrix_size_bound X Aᵀ := by
  rintro ⟨A, h, rfl⟩
  exact ⟨Aᵀ, fun i j => h j i, rfl⟩
theorem rational_matrix_size_bound.sub' {m' n' : Type} (e : m' → m) (f : n' → n) : rational_matrix_size_bound X A → rational_matrix_size_bound X (A.submatrix e f) := by
  rintro ⟨A, h, rfl⟩
  exact ⟨A.submatrix e f, fun i j => h _ _, rfl⟩
theorem rational_matrix_size_bound.mul [Fintype m] {A : Matrix k m ℚ} : rational_matrix_size_bound X A → rational_matrix_size_bound Y B → rational_matrix_size_bound (Fintype.card m * (X * Y)) (A * B) := by
  rintro ⟨A, h, rfl⟩ ⟨B, h', rfl⟩
  exact ⟨A * B, fun i j => abs_dot_product_le_1 (h i) fun l => h' l j, matrix_extension_mul ℚ A B⟩
theorem rational_matrix_size_bound.smul (q : ℕ) : rational_matrix_size_bound X A → rational_matrix_size_bound (q * X) ((q : ℚ) • A) := by
  rintro ⟨A, h, rfl⟩
  refine ⟨(q : ℤ) • A, fun i j => ?_, by ext; simp⟩
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (h i j) (Nat.cast_nonneg _)
theorem matrix_condition_zero : rational_matrix_size_bound X (0 : Matrix m n ℚ) := bounded_matrix_iff.2 fun _ _ => ⟨0, by simp, by simp⟩
theorem rational_matrix_size_one [DecidableEq n] : rational_matrix_size_bound 1 (1 : Matrix n n ℚ) := bounded_matrix_iff.2 fun i j =>
  ⟨if i = j then 1 else 0, by split_ifs <;> simp, by simp [one_apply]⟩
theorem rational_size_single_one [DecidableEq m] [DecidableEq n] (a : m) (b : n) : rational_matrix_size_bound 1 (single a b (1 : ℚ)) := bounded_matrix_iff.2 fun i j =>
  ⟨if a = i ∧ b = j then 1 else 0, by split_ifs <;> simp, by simp [single]⟩
theorem finite_index_span_condition_mono {U : Submodule ℚ (Matrix m n ℚ)} (h : finite_index_span_condition U X) (hX : X ≤ Y) : finite_index_span_condition U Y :=
  h.trans (Submodule.span_mono fun _ hA => ⟨hA.1, rational_matrix_size_bound.mono hA.2 hX⟩)
end
theorem mem_of_mem_extend_matrix_subspace (U : Submodule ℚ (Matrix m n ℚ)) : extend_matrix_subspace ℚ U = U := by
  rw [extend_matrix_subspace, show (fun A : Matrix m n ℚ => A.map (Rat.cast : ℚ → ℚ)) = id from rfl, Set.image_id, Submodule.span_eq]
theorem extend_matrix_subspace_le (K : Type) [Field K] [CharZero K] {U : Submodule ℚ (Matrix m n ℚ)} {s : Set (Matrix m n ℚ)}
    (h : U ≤ Submodule.span ℚ s) (N : Submodule K (Matrix m n K)) (hs : ∀ x ∈ s, x.map (Rat.cast : ℚ → K) ∈ N) :
    extend_matrix_subspace K U ≤ N := Submodule.span_le.2 (Set.image_subset_iff.2 fun _ hx =>
  Submodule.span_le (p := (N.restrictScalars ℚ).comap (Algebra.linearMap ℚ K).mapMatrix) |>.2 hs (h hx))
def matrix_equiv_prod_fun (K : Type) [CommRing K] : Matrix m n K ≃ₗ[K] (m × n → K) where
  toFun x i := x i.1 i.2
  invFun y := of fun i j => y (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
theorem rational_matrix_mem_subspace {U : Submodule ℚ (Matrix m n ℚ)} {ι : Type} {A : ι → Matrix m n ℤ} (h : ∀ i, rational_box_approximation_of_definable_1 ℚ (A i) ∈ U)
    {z : m × n → ℤ} (hz : z ∈ Submodule.span ℤ (Set.range fun i => matrix_equiv_prod_fun ℤ (A i))) : rational_box_approximation_of_definable_1 ℚ ((matrix_equiv_prod_fun ℤ).symm z) ∈ U :=
  Submodule.span_le (p := (U.restrictScalars ℤ).comap (int_matrix_cast ℚ ∘ₗ (matrix_equiv_prod_fun ℤ).symm.toLinearMap)) |>.2
    (Set.range_subset_iff.2 h) hz

variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {U W : Submodule ℚ (Matrix m n ℚ)} {N X : ℕ}
theorem exists_dual_coordinate_expansion (hU : finite_index_span_condition U N) : ∃ (h l : m × n → Matrix m n ℤ) (D : ℤ), D ≠ 0 ∧
    (∀ k i j, |h k i j| ≤ analytic_growth_bound_of_local_estimates (m × n) N ∧ |l k i j| ≤ analytic_growth_bound_of_local_estimates (m × n) N) ∧ (∀ k, rational_box_approximation_of_definable_1 ℚ (h k) ∈ U) ∧
    ∀ (K : Type) [Field K] [CharZero K] (Y : Matrix m n K), (Y ∈ extend_matrix_subspace K U → ∀ k, matrix_equiv_prod_fun K (rational_box_approximation_of_definable_1 K (l k)) ⬝ᵥ matrix_equiv_prod_fun K Y = 0) ∧
      ((∀ k, matrix_equiv_prod_fun K (rational_box_approximation_of_definable_1 K (l k)) ⬝ᵥ matrix_equiv_prod_fun K Y = 0) → (D : K) • Y = ∑ k, Y k.1 k.2 • rational_box_approximation_of_definable_1 K (h k)) := by
  obtain ⟨H, D, h1, h2, h3, h4, h5⟩ := local_bound_matrix_image (fun i : {B : Matrix m n ℤ // (∀ i j, |B i j| ≤ N) ∧ rational_box_approximation_of_definable_1 ℚ B ∈ U} =>
    matrix_equiv_prod_fun ℤ i.1) N fun i k => i.2.1 _ _
  refine ⟨fun k => (matrix_equiv_prod_fun ℤ).symm (H k), fun k => (matrix_equiv_prod_fun ℤ).symm ((D • 1 - H : Matrix (m × n) (m × n) ℤ) k), D, h1,
    fun k i j => h2 k (i, j), fun k => rational_matrix_mem_subspace (fun i => i.2.2) (h5 k), fun K _ _ Y => ⟨fun hY => ?_, fun hY => ?_⟩⟩
  · refine fun k => congrFun (LinearMap.mem_ker.1
      (extend_matrix_subspace_le K hU (LinearMap.ker ((rational_box_approximation_of_definable_1 K (D • 1 - H : Matrix (m × n) (m × n) ℤ)).mulVecLin ∘ₗ (matrix_equiv_prod_fun K).toLinearMap)) ?_ hY)) k
    rintro _ ⟨hx, B, hB, rfl⟩
    rw [map_rational_box]
    refine (integer_scaling_mul_vec K _ (matrix_equiv_prod_fun ℤ B)).symm.trans ?_
    rw [sub_mulVec, smul_mulVec, one_mulVec, h4 ⟨B, hB, hx⟩, sub_self]
    exact funext fun _ => Int.cast_zero
  · ext i j
    have abv_100 : ∑ k, (((D • 1 - H : Matrix (m × n) (m × n) ℤ) (i, j) k : ℤ) : K) * Y k.1 k.2 = 0 := hY (i, j)
    have h7 : ∀ k, H k (i, j) = H (i, j) k := fun k => congrFun (congrFun h3 (i, j)) k
    rw [Matrix.sum_apply]
    show (D : K) * Y i j = ∑ k, Y k.1 k.2 * ((H k (i, j) : ℤ) : K)
    simpa [Matrix.intCast_apply, sub_mul, sub_eq_zero, h7, mul_comm (Y _ _)] using abv_100

theorem modular_transition (hU : finite_index_span_condition U N) {y : Matrix m n ℝ} (hy : y ∈ extend_matrix_subspace ℝ U) : ∃ z : Matrix m n ℤ, rational_box_approximation_of_definable_1 ℚ z ∈ U ∧
    ∀ i j, |y i j - z i j| ≤ (Fintype.card (m × n) * analytic_growth_bound_of_local_estimates (m × n) N : ℕ) := by
  obtain ⟨h, l, D, h1, h2, h3, h4⟩ := exists_dual_coordinate_expansion hU
  have h5 := (h4 ℝ y).2 ((h4 ℝ y).1 hy)
  refine ⟨∑ k, ⌊y k.1 k.2 / D⌋ • h k, ?_, fun i j => ?_⟩
  · show int_matrix_cast ℚ _ ∈ U
    rw [map_sum]
    exact U.sum_mem fun k _ => map_smul (int_matrix_cast ℚ) _ (h k) ▸ U.smul_of_tower_mem _ (h3 k)
  · have abv_100 : y i j = ∑ k, y k.1 k.2 / D * h k i j := by
      have := congrFun (congrFun h5 i) j
      rw [Matrix.sum_apply] at this
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      rw [eq_div_iff (Int.cast_ne_zero.2 h1), mul_comm]
      exact this
    rw [abv_100, Matrix.sum_apply, Int.cast_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (analytic_growth_bound_of_local_estimates (m × n) N : ℝ)
      fun k _ => ?_).trans_eq (by simp))
    rw [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, ← sub_mul, abs_mul, Int.self_sub_floor,
      abs_of_nonneg (Int.fract_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le).trans (by exact_mod_cast (h2 k i j).1)

def SmoothHypersurfaces_1 (X : ℕ) (l : Matrix m n ℚ →ₗ[ℚ] ℚ) : Prop := rational_matrix_size_bound X (of fun i j => l (single i j 1))
def BlockNormalFormConditions (U : Submodule ℚ (Matrix m n ℚ)) (X : ℕ) : Prop :=
  ∃ Λ : Set (Matrix m n ℚ →ₗ[ℚ] ℚ), (∀ l ∈ Λ, SmoothHypersurfaces_1 X l) ∧ ∀ x, x ∈ U ↔ ∀ l ∈ Λ, l x = 0
theorem matrix_functional_eq_dot_product {K : Type} [Field K] (l : Matrix m n K →ₗ[K] K) (x : Matrix m n K) :
    l x = matrix_equiv_prod_fun K (of fun i j => l (single i j 1)) ⬝ᵥ matrix_equiv_prod_fun K x := by
  conv_lhs => rw [matrix_eq_sum_single x]
  simp only [map_sum]
  rw [dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  show _ = l (single i j 1) * x i j
  rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
theorem SmoothHypersurfaces_1.val {l : Matrix m n ℚ →ₗ[ℚ] ℚ} {A : Matrix m n ℚ} : SmoothHypersurfaces_1 X l → rational_matrix_size_bound N A →
    ∃ z : ℤ, |z| ≤ (Fintype.card (m × n) * (X * N) : ℕ) ∧ (z : ℚ) = l A := by
  rintro ⟨B, h, e⟩ ⟨A, h', rfl⟩
  refine ⟨matrix_equiv_prod_fun ℤ B ⬝ᵥ matrix_equiv_prod_fun ℤ A, abs_dot_product_le_1 (fun k => h _ _) fun k => h' _ _, ?_⟩
  rw [matrix_functional_eq_dot_product, ← e]
  exact RingHom.map_dotProduct (Int.castRingHom ℚ) _ _
theorem block_normal_form_of_finite_span (hU : finite_index_span_condition U N) : BlockNormalFormConditions U (analytic_growth_bound_of_local_estimates (m × n) N) := by
  obtain ⟨h, l, D, h1, h2, h3, h4⟩ := exists_dual_coordinate_expansion hU
  refine ⟨Set.range fun k => dotProductBilin ℚ ℚ (matrix_equiv_prod_fun ℚ (rational_box_approximation_of_definable_1 ℚ (l k))) ∘ₗ (matrix_equiv_prod_fun ℚ).toLinearMap, ?_, fun x => ?_⟩
  · rintro _ ⟨k, rfl⟩
    refine ⟨l k, fun i j => (h2 k i j).2, Matrix.ext fun i j => ?_⟩
    have : matrix_equiv_prod_fun ℚ (single i j 1) = Pi.single (i, j) 1 := funext fun p => by
      show single i j (1 : ℚ) p.1 p.2 = _
      simp [single, Pi.single_apply, Prod.ext_iff, eq_comm]
    show _ = _ ⬝ᵥ matrix_equiv_prod_fun ℚ (single i j 1)
    rw [this, dotProduct_single, mul_one]
    rfl
  · rw [Set.forall_mem_range]
    refine ⟨fun hx => (h4 ℚ x).1 ((mem_of_mem_extend_matrix_subspace U).symm ▸ hx), fun hx => ?_⟩
    rw [← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℚ).2 h1), (h4 ℚ x).2 hx]
    exact U.sum_mem fun k _ => U.smul_mem _ (h3 k)
theorem finite_index_span_of_local_estimate : BlockNormalFormConditions U X → finite_index_span_condition U (analytic_growth_bound_of_local_estimates (m × n) X) := by
  rintro ⟨Λ, h1, h2⟩ x hx
  choose B hB hB' using fun l : Λ => h1 l.1 l.2
  obtain ⟨P, D, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := exists_local_modular_solution (fun l => matrix_equiv_prod_fun ℤ (B l)) X fun l k => hB l _ _
  have e : ∀ (l : Λ) y, l.1 y = exists_bounded_integer_scaling ℚ (matrix_equiv_prod_fun ℤ (B l)) ⬝ᵥ matrix_equiv_prod_fun ℚ y := fun l y => by rw [matrix_functional_eq_dot_product, ← hB' l]; rfl
  have h3 := congrArg (matrix_equiv_prod_fun ℚ).symm (transpose_mul_form_eq_form_mul ℚ (matrix_equiv_prod_fun ℚ x) fun l => (e l x).symm.trans ((h2 x).1 hx l.1 l.2))
  rw [map_smul, LinearEquiv.symm_apply_apply, map_sum] at h3
  rw [← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℚ).2 p1), h3]
  refine Submodule.sum_mem _ fun k _ => map_smul (matrix_equiv_prod_fun ℚ).symm _ (exists_bounded_integer_scaling ℚ (P k)) ▸ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨(h2 _).2 fun l hl => ?_, (matrix_equiv_prod_fun ℤ).symm (P k), fun i j => p2 _ _, rfl⟩)
  refine (e ⟨l, hl⟩ _).trans ((RingHom.map_dotProduct (Int.castRingHom ℚ) _ (P k)).symm.trans ?_)
  rw [projection_eq_of_bracket_eq_zero, map_zero]
omit [Fintype m] [Fintype n] in
theorem BlockNormalFormConditions.log_quadratic_bound : BlockNormalFormConditions U N → BlockNormalFormConditions W X → BlockNormalFormConditions (U ⊓ W) (N + X) := fun ⟨Λ, h1, h2⟩ ⟨Λ', h_loc_21736, h2'⟩ =>
  ⟨Λ ∪ Λ', fun l hl => hl.elim (fun h => rational_matrix_size_bound.mono (h1 l h) (by omega)) fun h => rational_matrix_size_bound.mono (h_loc_21736 l h) (by omega), fun x => by
    rw [Submodule.mem_inf, h2, h2', Set.forall_mem_union]⟩
omit [DecidableEq m] [DecidableEq n] in
theorem exists_finite_index_span (U : Submodule ℚ (Matrix m n ℚ)) : ∃ N, finite_index_span_condition U N := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian U
  obtain ⟨⟨q, hq⟩, h1⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : s × m × n => p.1.1 p.2.1 p.2.2
  choose z hz using h1
  obtain ⟨N, hN⟩ := (Set.finite_range fun p => (z p).natAbs).bddAbove
  refine ⟨N, hs.ge.trans (Submodule.span_le.2 fun x hx => ?_)⟩
  rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℚ).2 (nonZeroDivisors.ne_zero hq))]
  refine Submodule.subset_span ⟨U.smul_mem _ (hs ▸ Submodule.subset_span hx), bounded_matrix_iff.2 fun i j =>
    ⟨z (⟨x, hx⟩, i, j), ?_, by simpa using hz (⟨x, hx⟩, i, j)⟩⟩
  rw [← Int.natCast_natAbs]
  exact_mod_cast hN ⟨_, rfl⟩
theorem exists_polynomial_index_bound (W : Submodule ℚ (Matrix m n ℚ)) : ∃ f, Poly f ∧ ∀ U N, BlockNormalFormConditions U N → finite_index_span_condition (U ⊓ W) (f N) :=
  let ⟨_, h⟩ := exists_finite_index_span W
  ⟨_, (local_estimate_polynomial _).comp (Poly.analytic_at_matrix_of.add (.const _)), fun _ _ hU => finite_index_span_of_local_estimate (hU.log_quadratic_bound (block_normal_form_of_finite_span h))⟩
theorem exists_polynomial_lie_subalgebra_bound (n : Type) [Fintype n] [DecidableEq n] : ∃ f, Poly f ∧ ∀ (𝔪 : LieSubalgebra ℚ (Matrix n n ℚ)) N,
    finite_index_span_condition 𝔪.toSubmodule N → BlockNormalFormConditions 𝔪.normalizer.toSubmodule (f N) := by
  refine ⟨_, (Poly.const (Fintype.card (n × n))).mul ((local_estimate_polynomial (n × n)).mul
    (((Poly.const (Fintype.card n)).mul ((Poly.const 1).mul .analytic_at_matrix_of)).add
      ((Poly.const (Fintype.card n)).mul (Poly.analytic_at_matrix_of.mul (.const 1))))), fun 𝔪 N h => ?_⟩
  obtain ⟨Λ, h1, h2⟩ := block_normal_form_of_finite_span h
  refine ⟨{l' | ∃ l ∈ Λ, ∃ y ∈ 𝔪, rational_matrix_size_bound N y ∧ l' = l ∘ₗ (LinearMap.mulRight ℚ y - LinearMap.mulLeft ℚ y)}, ?_, fun x => ?_⟩
  · rintro _ ⟨l, hl, y, -, hy, rfl⟩
    exact bounded_matrix_iff.2 fun i j => (h1 l hl).val (((rational_size_single_one i j).mul hy).fg_adjoin_and_is_transcendence_basis (hy.mul (rational_size_single_one i j)))
  · refine (𝔪.mem_normalizer_iff x).trans ⟨?_, fun hx y hy => ?_⟩
    · rintro hx _ ⟨l, hl, y, hy, -, rfl⟩
      exact (h2 _).1 (hx y hy) l hl
    · exact Submodule.span_le (p := 𝔪.toSubmodule.comap (LinearMap.mulLeft ℚ x - LinearMap.mulRight ℚ x)) |>.2
        (fun z hz => (h2 _).2 fun l hl => hx _ ⟨l, hl, z, hz.1, hz.2, rfl⟩) (h hy)

omit [DecidableEq m] [DecidableEq n] in
theorem kronecker_mul_vec_matrix {K : Type} [CommRing K] (A : Matrix m m K) (B : Matrix n n K) (x : Matrix m n K) :
    (A ⊗ₖ Bᵀ) *ᵥ matrix_equiv_prod_fun K x = matrix_equiv_prod_fun K (A * x * B) := by
  funext p
  show ∑ q : m × n, A p.1 q.1 * B q.2 p.2 * x q.1 q.2 = ∑ j, (∑ i, A p.1 i * x i j) * B j p.2
  rw [Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
omit [DecidableEq m] [DecidableEq n] in
theorem tensor_coordinate_dot_product {K : Type} [CommRing K] (x y : Matrix m n K) : matrix_equiv_prod_fun K x ⬝ᵥ matrix_equiv_prod_fun K y = (xᵀ * y).trace :=
  Fintype.sum_prod_type_right _

theorem dist_le_of_rare_residue_error (s1 : coordinate_degree_condition) (mul_vec_eq_zero_of_det_ne_zero : TypeARootRelations) (det_102 : obs_100) (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {c : ℝ}
    (hc : 0 < c) : ∃ f, Poly f ∧ ∀ (Q : Matrix m m ℝ) χ (Q' : Matrix n n ℝ) χ' (E : Matrix m m ℤ) (E' : Matrix n n ℤ)
      (U : Submodule ℚ (Matrix m n ℚ)) (𝒢 : Set (Matrix m n ℤ)) (X : ℕ), DifferentialHeightData c Q χ → DifferentialHeightData c Q' χ' →
      (∀ x ∈ 𝒢, rational_box_approximation_of_definable_1 ℚ x ∈ U) → U ≤ Submodule.span ℚ (rational_box_approximation_of_definable_1 ℚ '' 𝒢) → (∀ x ∈ 𝒢, ∀ y ∈ 𝒢, |((E * x * E')ᵀ * y).trace| ≤ X) →
      (∀ x ∈ U, ∃ z ∈ extend_matrix_subspace ℝ U, Q * exists_positive_trace_ratio x * Q' = rational_box_approximation_of_definable_1 ℝ E * z * rational_box_approximation_of_definable_1 ℝ E') → finite_index_span_condition U (f X) := by
  obtain ⟨C, hC⟩ := det_102 (m × n) (c ^ 2) (by positivity)
  obtain ⟨c', -, hc'⟩ := s1 (m × n) (c ^ 2) (by positivity)
  refine ⟨_, (Poly.const ⌈C⌉₊).mul ((((polynomial_norm_sum_of_squares (m × n)).pow 2).mul (.const (Fintype.card (m × n)))).add (.const 1)),
    fun Q χ Q' χ' E E' U 𝒢 X w w' g1 g2 lift_compatibility_of_intertwining level_subgroup_of_matrix_and_polynomial => ?_⟩
  have hw := ((mul_vec_eq_zero_of_det_ne_zero m n c Q χ hc w).2 Q' χ' w').1
  have hp := (hc' _ _ hw).1
  have hu := hp.det_pos.ne'.isUnit
  obtain ⟨H, D, h1, h2, h3, h4, h5, -, h7⟩ := proj (fun x : 𝒢 => matrix_equiv_prod_fun ℤ x.1) _ (E ⊗ₖ E'ᵀ) X hp (fun x => by
      obtain ⟨z, hz, e⟩ := level_subgroup_of_matrix_and_polynomial _ (g1 x.1 x.2)
      refine ⟨matrix_equiv_prod_fun ℝ z, extend_matrix_subspace_le ℝ g2 ((Submodule.span ℝ _).comap (matrix_equiv_prod_fun ℝ).toLinearMap) ?_ hz, ?_⟩
      · rintro _ ⟨y, hy, rfl⟩
        rw [map_rational_box]
        exact Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩
      · rw [exists_positive_trace_ratio, map_rational_box] at e
        rw [← w'.1.eq, show real_matrix_of_int (E ⊗ₖ E'ᵀ) = rational_box_approximation_of_definable_1 ℝ E ⊗ₖ (rational_box_approximation_of_definable_1 ℝ E')ᵀ from Matrix.ext fun _ _ => Int.cast_mul _ _,
          kronecker_mul_vec_matrix, ← e]
        exact kronecker_mul_vec_matrix Q Q' (rational_box_approximation_of_definable_1 ℝ x.1))
    fun x y => by rw [kronecker_mul_vec_matrix, tensor_coordinate_dot_product]; exact lift_compatibility_of_intertwining _ x.2 _ y.2
  have h_loc_9582 := hC _ _ ((norm_sq_mul_pow_le_sum_of_squares (m × n) X ^ 2 * Fintype.card (m × n) + 1 : ℕ) : ℝ) {H} hw (by positivity) (by
      rintro _ rfl
      rw [h5, trace_mul_comm, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hu, real_matrix_of_int, ← matrix_extension_mul]
      refine (AddMonoidHom.map_trace (Int.castAddHom ℝ) _).symm.trans_le ?_
      have := mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2)
        (Nat.cast_nonneg (α := ℤ) (Fintype.card (m × n)))
      rw [Int.coe_castAddHom]
      beta_reduce
      exact_mod_cast (h7.trans this).trans (le_add_of_nonneg_right zero_le_one)) H rfl (by
      rw [Matrix.mul_assoc, h5, nonsing_inv_mul_cancel_left _ _ hu]
      exact Submodule.subset_span ⟨H, rfl, rfl⟩)
  refine g2.trans (Submodule.span_le.2 ?_)
  rintro _ ⟨x, hx, rfl⟩
  have h_loc_102 : (D : ℚ) • rational_box_approximation_of_definable_1 ℚ x = ∑ k, (x k.1 k.2 : ℚ) • rational_box_approximation_of_definable_1 ℚ ((matrix_equiv_prod_fun ℤ).symm (Hᵀ k)) := by
    ext i j
    have : ∑ k, H (i, j) k * x k.1 k.2 = D * x i j := congrFun (h3 ⟨x, hx⟩) (i, j)
    rw [Matrix.sum_apply]
    show (D : ℚ) * (x i j : ℤ) = ∑ k, (x k.1 k.2 : ℚ) * (H (i, j) k : ℤ)
    simp only [mul_comm (H _ _)] at this
    exact_mod_cast this.symm
  rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℚ).2 h1), h_loc_102]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨rational_matrix_mem_subspace (fun y : 𝒢 => g1 y.1 y.2) (h4 k), _, fun i j => ?_, rfl⟩)
  have := (h_loc_9582 (i, j) k).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg _))
  show |H (i, j) k| ≤ _
  exact_mod_cast this

end is_admissible_matrix.period_coordinate_list
