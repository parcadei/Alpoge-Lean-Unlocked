import P.ExistsBoundedAnnihilatorOfAeval_M58032
import P.DifferentialHeightData_M94773
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.period_coordinate_list
open Matrix Complex SiegelGeometry Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def Poly (f : ℕ → ℕ) : Prop := ∃ e : ℕ, ∀ N, f N ≤ (N + 2) ^ e
theorem Poly.const (c : ℕ) : Poly fun _ => c :=
  ⟨c, fun N => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) c)⟩
theorem Poly.analytic_at_matrix_of : Poly fun N => N := ⟨1, fun N => by simp⟩
theorem Poly.mul {f h : ℕ → ℕ} : Poly f → Poly h → Poly fun N => f N * h N :=
  fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, fun N => pow_add (N + 2) a b ▸ Nat.mul_le_mul (ha N) (hb N)⟩
theorem Poly.add {f h : ℕ → ℕ} : Poly f → Poly h → Poly fun N => f N + h N :=
  fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b + 1, fun N => by
    have h1 := (ha N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
    have h2 := (hb N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
    rw [pow_succ]
    nlinarith [Nat.zero_le ((N + 2) ^ (a + b) * N)]⟩
theorem Poly.pow {f : ℕ → ℕ} (k : ℕ) : Poly f → Poly fun N => f N ^ k :=
  fun ⟨a, ha⟩ => ⟨a * k, fun N => pow_mul (N + 2) a k ▸ Nat.pow_le_pow_left (ha N) k⟩
theorem Poly.comp {f h : ℕ → ℕ} : Poly f → Poly h → Poly fun N => f (h N) := fun ⟨a, ha⟩ hh =>
  ((hh.add (.const 2)).pow a).imp fun _ hb N => (ha _).trans (hb N)

variable {κ ι : Type} [Fintype κ] [DecidableEq κ]
def exists_bounded_integer_scaling (K : Type) [Ring K] (x : κ → ℤ) : κ → K := fun k => x k
omit [DecidableEq κ] in
theorem integer_scaling_mul_vec (K : Type) [Ring K] {κ' : Type} (H : Matrix κ' κ ℤ) (x : κ → ℤ) :
    exists_bounded_integer_scaling K (H *ᵥ x) = H.map (Int.cast : ℤ → K) *ᵥ exists_bounded_integer_scaling K x := funext fun i => RingHom.map_mulVec (Int.castRingHom K) H x i
def norm_sq_mul_pow_le_sum_of_squares (κ : Type) [Fintype κ] (X : ℕ) : ℕ := (Fintype.card κ).factorial * (X + 1) ^ Fintype.card κ
theorem polynomial_norm_sum_of_squares (κ : Type) [Fintype κ] : Poly (norm_sq_mul_pow_le_sum_of_squares κ) := (Poly.const _).mul ((Poly.analytic_at_matrix_of.add (.const 1)).pow _)

theorem proj (A : ι → κ → ℤ) (Q : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (X : ℕ) (hQ : Q.PosDef)
    (hE : ∀ i, ∃ y ∈ Submodule.span ℝ (Set.range fun i => exists_bounded_integer_scaling ℝ (A i)), Q *ᵥ exists_bounded_integer_scaling ℝ (A i) = real_matrix_of_int E *ᵥ y)
    (hX : ∀ i j, |(E *ᵥ A i) ⬝ᵥ A j| ≤ X) : ∃ (H : Matrix κ κ ℤ) (D : ℤ), D ≠ 0 ∧ |D| ≤ norm_sq_mul_pow_le_sum_of_squares κ X ∧
      (∀ i, H *ᵥ A i = D • A i) ∧ (∀ k, Hᵀ k ∈ Submodule.span ℤ (Set.range A)) ∧ (real_matrix_of_int H)ᵀ * Q = Q * real_matrix_of_int H ∧
      H * H = D • H ∧ (H * H).trace ≤ D ^ 2 * Fintype.card κ := by
  classical
  obtain ⟨σ, a, -, commuting_matrix_polynomial_relation, hli⟩ := exists_linearIndependent' ℝ fun i => exists_bounded_integer_scaling ℝ (A i)
  have : Finite σ := hli.finite
  have : Fintype σ := Fintype.ofFinite σ
  have hc : Fintype.card σ ≤ Fintype.card κ := by simpa using hli.fintype_card_le_finrank
  let C : Matrix κ σ ℤ := of fun k j => A (a j) k
  let φ := Int.castRingHom ℝ
  have h_mem_236 : ∀ y ∈ Submodule.span ℝ (Set.range fun i => exists_bounded_integer_scaling ℝ (A i)), ∃ t, C.map φ *ᵥ t = y := fun y hy => by
    have : y ∈ LinearMap.range (C.map φ).mulVecLin := by
      rw [range_mulVecLin]
      exact commuting_matrix_polynomial_relation.symm.le hy
    exact this
  choose y hy hy' using hE
  choose t ht using fun j => h_mem_236 _ (hy (a j))
  have h1 : Q * C.map φ = (E * C).map φ * (of t)ᵀ := by
    rw [Matrix.map_mul, Matrix.mul_assoc]
    ext k j
    have := congrFun (hy' (a j)) k
    rw [← ht j] at this
    exact this
  have hQs : Qᵀ = Q := hQ.1.eq
  have hM : ((C.map φ)ᵀ * Q * C.map φ).PosDef := hQ.conjTranspose_mul_mul_same (mulVec_injective_iff.2 hli)
  obtain ⟨F, hF⟩ : ∃ F, F = E * C := ⟨_, rfl⟩
  rw [← hF] at h1
  obtain ⟨G, hG⟩ : ∃ G, G = Fᵀ * C := ⟨_, rfl⟩
  have h2 : (C.map φ)ᵀ * Q = of t * (F.map φ)ᵀ := by
    rw [← hQs, ← transpose_mul, h1, transpose_mul, transpose_transpose]
  have h3 : (C.map φ)ᵀ * Q * C.map φ = of t * G.map φ := by
    rw [h2, hG, Matrix.map_mul, Matrix.mul_assoc]
    rfl
  have hD : G.det ≠ 0 := fun h0 => by
    have := hM.det_pos.ne'
    rw [h3, det_mul, show (G.map φ).det = φ G.det from (φ.map_det G).symm, h0, map_zero, mul_zero] at this
    exact this rfl
  have h4 : C * G.adjugate * Fᵀ * C = G.det • C := by
    rw [Matrix.mul_assoc, ← hG, Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one]
  have h5 : C * G.adjugate * Fᵀ * (C * G.adjugate * Fᵀ) = G.det • (C * G.adjugate * Fᵀ) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h4, Matrix.smul_mul, Matrix.smul_mul]
  have eval2_smul_of_is_homogeneous : ∀ {m n : Type} (Z : Matrix m n ℤ), (G.det • Z).map φ = (G.det : ℝ) • Z.map φ := fun Z => by
    ext i j
    simp [φ]
  refine ⟨C * G.adjugate * Fᵀ, G.det, hD, ?_, fun i => ?_, fun k => ?_, ?_, h5, ?_⟩
  · refine (Matrix.det_le (abv := AbsoluteValue.abs) (x := (X : ℤ) + 1) fun j j' => ?_).trans ?_
    · rw [hG, hF]
      exact (hX (a j) (a j')).trans (by linarith)
    · rw [nsmul_eq_mul, norm_sq_mul_pow_le_sum_of_squares]
      push_cast
      exact mul_le_mul (by exact_mod_cast Nat.factorial_le hc) (pow_le_pow_right₀ (by linarith [X.cast_nonneg (α := ℤ)]) hc)
        (by positivity) (by positivity)
  · obtain ⟨s, hs⟩ := h_mem_236 (exists_bounded_integer_scaling ℝ (A i)) (Submodule.subset_span ⟨i, rfl⟩)
    have abv_100 : exists_bounded_integer_scaling ℝ ((C * G.adjugate * Fᵀ) *ᵥ A i) = (G.det : ℝ) • exists_bounded_integer_scaling ℝ (A i) := by
      rw [integer_scaling_mul_vec, ← hs, mulVec_mulVec, ← smul_mulVec, ← eval2_smul_of_is_homogeneous, ← h4, Matrix.map_mul (M := C)]
      rfl
    funext k
    have := congrFun abv_100 k
    simp only [exists_bounded_integer_scaling, Pi.smul_apply, smul_eq_mul] at this ⊢
    exact_mod_cast this
  · have : (C * G.adjugate * Fᵀ)ᵀ k ∈ LinearMap.range C.mulVecLin :=
      ⟨fun j => (G.adjugate * Fᵀ) j k, by rw [Matrix.mul_assoc]; rfl⟩
    rw [range_mulVecLin] at this
    exact Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨a j, rfl⟩) this
  · have abv_100 : G.map φ * G.adjugate.map φ = (G.det : ℝ) • 1 := by
      rw [← Matrix.map_mul, mul_adjugate, eval2_smul_of_is_homogeneous, Matrix.map_one _ (map_zero φ) (map_one φ)]
    have h7 : G.adjugate.map φ * (F.map φ)ᵀ = (G.det : ℝ) • (((C.map φ)ᵀ * Q * C.map φ)⁻¹ * ((C.map φ)ᵀ * Q)) := by
      rw [← nonsing_inv_mul_cancel_left _ (G.adjugate.map φ * (F.map φ)ᵀ) hM.det_pos.ne'.isUnit, ← Matrix.mul_smul]
      congr 1
      rw [h3, h2, Matrix.mul_assoc, ← Matrix.mul_assoc (G.map φ), abv_100, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul]
    have h_loc_9582 : real_matrix_of_int (C * G.adjugate * Fᵀ) = C.map φ * (G.adjugate.map φ * (F.map φ)ᵀ) := by
      rw [← Matrix.mul_assoc, ← Matrix.map_mul]
      exact Matrix.map_mul (f := φ)
    have h_loc_102 : (((C.map φ)ᵀ * Q * C.map φ)⁻¹)ᵀ = _ := hM.inv.1.eq
    rw [h_loc_9582, h7]
    generalize ((C.map φ)ᵀ * Q * C.map φ)⁻¹ = W at h_loc_102
    simp only [transpose_mul, transpose_smul, transpose_transpose, hQs, h_loc_102, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc]
  · rw [h5, trace_smul, trace_mul_cycle, ← hG, mul_adjugate, trace_smul, trace_one, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (sq_nonneg _)

def analytic_growth_bound_of_local_estimates (κ : Type) [Fintype κ] (N : ℕ) : ℕ := norm_sq_mul_pow_le_sum_of_squares κ (Fintype.card κ * (N * N))
theorem local_estimate_polynomial (κ : Type) [Fintype κ] : Poly (analytic_growth_bound_of_local_estimates κ) := (polynomial_norm_sum_of_squares κ).comp ((Poly.const _).mul (Poly.analytic_at_matrix_of.mul .analytic_at_matrix_of))
omit [DecidableEq κ] in
theorem abs_dot_product_le_1 {x y : κ → ℤ} {X Y : ℕ} (hx : ∀ k, |x k| ≤ X) (hy : ∀ k, |y k| ≤ Y) :
    |x ⬝ᵥ y| ≤ (Fintype.card κ * (X * Y) : ℕ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((X : ℤ) * Y) fun k _ => ?_).trans_eq ?_)
  · rw [abs_mul]
    exact mul_le_mul (hx k) (hy k) (abs_nonneg _) (Nat.cast_nonneg _)
  · simp

theorem local_bound_matrix_image (A : ι → κ → ℤ) (N : ℕ) (hA : ∀ i k, |A i k| ≤ N) : ∃ (H : Matrix κ κ ℤ) (D : ℤ), D ≠ 0 ∧
    (∀ i j, |H i j| ≤ analytic_growth_bound_of_local_estimates κ N ∧ |(D • 1 - H : Matrix κ κ ℤ) i j| ≤ analytic_growth_bound_of_local_estimates κ N) ∧ Hᵀ = H ∧ (∀ i, H *ᵥ A i = D • A i) ∧
      ∀ k, H k ∈ Submodule.span ℤ (Set.range A) := by
  obtain ⟨H, D, h1, h2, h3, h4, h5, abv_100, -⟩ := proj A 1 1 _ .one
    (fun i => ⟨_, Submodule.subset_span ⟨i, rfl⟩, by rw [real_matrix_of_int, Matrix.map_one _ Int.cast_zero Int.cast_one]⟩)
    fun i j => by rw [one_mulVec]; exact abs_dot_product_le_1 (hA i) (hA j)
  have h7 : Hᵀ = H := by
    rw [Matrix.mul_one, Matrix.one_mul] at h5
    ext i j
    exact Int.cast_injective (α := ℝ) (congrFun (congrFun h5 i) j)
  have key : ∀ P : Matrix κ κ ℤ, Pᵀ = P → P * P = D • P → ∀ i j, |P i j| ≤ analytic_growth_bound_of_local_estimates κ N := fun P p1 p2 i j => by
    have a1 : ∀ j, P i j * P i j ≤ D * P i i := fun j => by
      have := congrFun (congrFun p2 i) i
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at this
      rw [← this]
      have projection_eq_of_bracket_eq_zero : ∀ k, P k i = P i k := fun k => congrFun (congrFun p1 i) k
      simp only [projection_eq_of_bracket_eq_zero]
      exact Finset.single_le_sum (f := fun k => P i k * P i k) (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
    exact (sq_le_sq.1 (by nlinarith [a1 i, a1 j, sq_nonneg (D - P i i)])).trans h2
  refine ⟨H, D, h1, fun i j => ⟨key H h7 abv_100 i j, key _ (by rw [transpose_sub, transpose_smul, transpose_one, h7])
    (by simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, abv_100, smul_sub, sub_self, sub_zero])
    i j⟩, h7, h3, fun k => h7 ▸ h4 k⟩

theorem exists_local_modular_solution (A : ι → κ → ℤ) (N : ℕ) (hA : ∀ i k, |A i k| ≤ N) : ∃ (P : Matrix κ κ ℤ) (D : ℤ), D ≠ 0 ∧
    (∀ i j, |P i j| ≤ analytic_growth_bound_of_local_estimates κ N) ∧ (∀ i k, A i ⬝ᵥ P k = 0) ∧ ∀ (K : Type) [Field K] (x : κ → K),
      (∀ i, exists_bounded_integer_scaling K (A i) ⬝ᵥ x = 0) → (D : K) • x = ∑ k, x k • exists_bounded_integer_scaling K (P k) := by
  obtain ⟨H, D, h1, h2, h3, h4, h5⟩ := local_bound_matrix_image A N hA
  refine ⟨D • 1 - H, D, h1, fun i j => (h2 i j).2, fun i k => ?_, fun K _ x hx => funext fun j => ?_⟩
  · rw [dotProduct_comm]
    show ((D • 1 - H : Matrix κ κ ℤ) *ᵥ A i) k = 0
    rw [sub_mulVec, smul_mulVec, one_mulVec, h4, sub_self]
    rfl
  · have abv_100 : ∀ z ∈ Submodule.span ℤ (Set.range A), exists_bounded_integer_scaling K z ⬝ᵥ x = 0 := fun z hz => by
      induction hz using Submodule.span_induction with
      | mem z hz => obtain ⟨i, rfl⟩ := hz; exact hx i
      | zero => simp [exists_bounded_integer_scaling, dotProduct]
      | add a b _ _ ha hb => rw [show exists_bounded_integer_scaling K (a + b) = exists_bounded_integer_scaling K a + exists_bounded_integer_scaling K b from funext fun k => Int.cast_add _ _,
          add_dotProduct, ha, hb, add_zero]
      | smul c a _ ha => rw [show exists_bounded_integer_scaling K (c • a) = (c : K) • exists_bounded_integer_scaling K a from funext fun k => Int.cast_mul _ _,
          smul_dotProduct, ha, smul_zero]
    have h7 := abv_100 _ (h5 j)
    simp only [exists_bounded_integer_scaling, dotProduct, mul_comm _ (x _)] at h7
    have h_loc_9582 : ∀ k, H k j = H j k := fun k => congrFun (congrFun h3 j) k
    simp [exists_bounded_integer_scaling, Matrix.intCast_apply, mul_sub, h_loc_9582, h7, mul_comm]

theorem exists_bounded_integral_solution : annihilator_continuity_condition_1 := by
  intro κ _
  classical
  obtain ⟨e, he⟩ := (local_estimate_polynomial κ).add (local_estimate_polynomial (Option κ))
  refine ⟨e, fun ι N A b h => ?_⟩
  have h0 : (analytic_growth_bound_of_local_estimates κ N : ℤ) + analytic_growth_bound_of_local_estimates (Option κ) N ≤ (N + 2) ^ e := by exact_mod_cast he N
  refine ⟨fun x hx => ?_, fun ⟨x, hx⟩ => ?_⟩
  · obtain ⟨P, D, h1, h2, h3, h4⟩ := exists_local_modular_solution A N fun i => (h i).2
    rw [← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℚ).2 h1), h4 ℚ x hx]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨P k, fun j => (h2 k j).trans (by linarith), fun i => h3 i k, rfl⟩)
  · obtain ⟨P, D, h1, h2, h3, h4⟩ := exists_local_modular_solution (fun i (k : Option κ) => k.elim (-b i) (A i)) N (by
      rintro i (_ | k)
      exacts [(abs_neg _).trans_le (h i).1, (h i).2 k])
    obtain ⟨k, hk⟩ : ∃ k, P k none ≠ 0 := by
      by_contra hn
      have := congrFun (h4 ℝ (fun k => k.elim 1 x) fun i => by simp [exists_bounded_integer_scaling, dotProduct, hx]) none
      simp [exists_bounded_integer_scaling, fun k => not_not.1 (not_exists.1 hn k), h1] at this
    refine ⟨(P k none).natAbs, fun j => (P k none).sign * P k (some j), Int.natAbs_pos.2 hk, ?_, fun j => ?_, fun i => ?_⟩
    · have : (((P k none).natAbs : ℕ) : ℤ) ≤ (N + 2) ^ e := by
        rw [Int.natCast_natAbs]
        exact (h2 k none).trans (by linarith)
      exact_mod_cast this
    · rw [abs_mul, Int.abs_sign_of_ne_zero hk, one_mul]
      exact (h2 k _).trans (by linarith)
    · have := h3 i k
      simp only [dotProduct, Fintype.sum_option, Option.elim] at this
      simp only [mul_left_comm _ (P k none).sign, ← Finset.mul_sum]
      rw [← Int.sign_mul_self_eq_natAbs, eq_neg_of_add_eq_zero_right this]
      ring

end is_admissible_matrix.period_coordinate_list
