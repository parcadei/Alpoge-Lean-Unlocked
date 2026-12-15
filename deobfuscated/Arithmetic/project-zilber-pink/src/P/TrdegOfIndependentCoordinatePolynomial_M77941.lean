import P.EigenvalueValuationEqOfIntegralLeftMul_M02963

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.complex_span_of_rational_vectors
open Matrix SiegelGeometry

def rational_matrix_size_bound {m n : Type} (Y k : ℕ) (M : Matrix m n ℚ) : Prop := ∀ i j, ∃ z : ℤ, |z| ≤ (Y + 2) ^ k ∧ (z : ℚ) = M i j
section
variable {l m n : Type} {Y a b : ℕ} {A B : Matrix m n ℚ}
theorem rational_matrix_size_bound.mono (h : rational_matrix_size_bound Y a A) (hab : a ≤ b) : rational_matrix_size_bound Y b A := fun i j =>
  (h i j).imp fun _ hz => ⟨hz.1.trans (pow_le_pow_right₀ (by omega) hab), hz.2⟩
theorem rational_matrix_size_bound.exists_bounded_local_ideal_expansion : rational_matrix_size_bound Y a (0 : Matrix m n ℚ) := fun _ _ => ⟨0, abs_zero.trans_le (by positivity), rfl⟩
theorem rational_matrix_size_bound.tendsto_of_flat_valuation_transfer [DecidableEq m] : rational_matrix_size_bound Y 0 (1 : Matrix m m ℚ) := fun i j => by
  by_cases h : i = j
  · exact ⟨1, by simp, by rw [h, Matrix.one_apply_eq, Int.cast_one]⟩
  · exact ⟨0, by simp, by simp [h]⟩
theorem rational_matrix_size_bound.exi_106 (h : rational_matrix_size_bound Y a A) : rational_matrix_size_bound Y a (-A) := fun i j => by
  obtain ⟨z, h1, h2⟩ := h i j
  exact ⟨-z, by rwa [abs_neg], by rw [Int.cast_neg, h2, Matrix.neg_apply]⟩
theorem rational_matrix_size_bound.trdeg_of_independent_coordinate_polynomials (h : rational_matrix_size_bound Y a A) : rational_matrix_size_bound Y a Aᵀ := fun i j => h j i
theorem rational_matrix_size_bound.smul {z : ℤ} (hz : |z| ≤ (Y + 2) ^ a) (h : rational_matrix_size_bound Y b A) : rational_matrix_size_bound Y (a + b) ((z : ℚ) • A) := fun i j => by
  obtain ⟨y, h1, h2⟩ := h i j
  exact ⟨z * y, by rw [abs_mul, pow_add]; gcongr, by rw [Int.cast_mul, h2, Matrix.smul_apply, smul_eq_mul]⟩
theorem rational_matrix_size_bound.pol_100 [Fintype l] {f : l → Matrix m n ℚ} (h : ∀ k, rational_matrix_size_bound Y a (f k)) : rational_matrix_size_bound Y (Fintype.card l + a) (∑ k, f k) := fun i j => by
  choose z h1 h2 using fun k => h k i j
  refine ⟨∑ k, z k, (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => h1 k).trans ?_),
    by simp only [Int.cast_sum, h2, Matrix.sum_apply]⟩
  rw [nsmul_eq_mul, pow_add]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast (Nat.lt_pow_self (by omega : 1 < Y + 2)).le
theorem rational_matrix_size_bound.add (h : rational_matrix_size_bound Y a A) (h' : rational_matrix_size_bound Y a B) : rational_matrix_size_bound Y (2 + a) (A + B) := by
  simpa using rational_matrix_size_bound.pol_100 (f := ![A, B]) (Fin.forall_fin_two.2 ⟨h, h'⟩)
theorem rational_matrix_size_bound.mul [Fintype m] {A : Matrix l m ℚ} (h : rational_matrix_size_bound Y a A) (h' : rational_matrix_size_bound Y b B) : rational_matrix_size_bound Y (Fintype.card m + (a + b)) (A * B) := by
  rw [show A * B = ∑ k, of fun i j => A i k * B k j by ext; simp [Matrix.mul_apply, Matrix.sum_apply]]
  refine rational_matrix_size_bound.pol_100 fun k i j => ?_
  obtain ⟨z, h1, h2⟩ := h i k
  obtain ⟨y, h3, h4⟩ := h' k j
  exact ⟨z * y, by rw [abs_mul, pow_add]; gcongr, by rw [Int.cast_mul, h2, h4, of_apply]⟩
theorem rational_matrix_size_bound.J (g : ℕ) : rational_matrix_size_bound Y 0 (J (Fin g) ℚ) := by
  rintro (i | i) (j | j)
  exacts [rational_matrix_size_bound.exists_bounded_local_ideal_expansion i j, rational_matrix_size_bound.tendsto_of_flat_valuation_transfer.exi_106 i j, rational_matrix_size_bound.tendsto_of_flat_valuation_transfer i j, rational_matrix_size_bound.exists_bounded_local_ideal_expansion i j]
theorem rational_matrix_size_bound.int {z : Matrix m n ℤ} (h : ∀ i j, |z i j| ≤ Y) : rational_matrix_size_bound Y 1 (z.map Int.cast) := fun i j =>
  ⟨z i j, by have := h i j; rw [pow_one]; omega, rfl⟩
theorem rational_matrix_size_bound.eval_sum_elim_eq_algebra_map_mul {g r : ℕ} (d : ℚ) {x : upper_half_plane_relation g ℚ} {v : is_admissible_matrix.is_projective_tensor_power g r ℚ} {v' S c e} (h1 : rational_matrix_size_bound Y a (d • x)) (h2 : rational_matrix_size_bound Y a (d • v))
    (h3 : rational_matrix_size_bound Y a (d • v')) (h4 : rational_matrix_size_bound Y a (d • S)) (h5 : rational_matrix_size_bound Y a (d • c)) (abv_100 : rational_matrix_size_bound Y a (d • e)) :
    rational_matrix_size_bound Y a (d • eval_sum_elim_eq_algebra_map_mul x v v' S c e) := fun i j => by
  have h0 : ∃ z : ℤ, |z| ≤ (Y + 2) ^ a ∧ (z : ℚ) = d • (0 : ℚ) := ⟨0, abs_zero.trans_le (by positivity), by simp⟩
  show ∃ z : ℤ, _ ∧ _ = d • fromBlocks x (fromCols 0 v) (fromRows v' 0) (fromBlocks c S 0 e) ((spe_100 g r).symm i) ((spe_100 g r).symm j)
  rcases (spe_100 g r).symm i with i | i | i <;> rcases (spe_100 g r).symm j with j | j | j
  exacts [h1 i j, h0, h2 i j, h3 i j, h5 i j, h4 i j, h0, h0, abv_100 i j]
theorem rational_matrix_size_bound.rel_index_bound_and_finite_cover {g r q q' : ℕ} {v : is_admissible_matrix.is_projective_tensor_power g r ℤ} {s : IteratedIdealBounds r ℤ} (h0 : 0 < q) (hq : q ≤ Y) (h_loc_23187 : 0 < q') (hq' : q' ≤ Y)
    (wed_100 : ∀ i j, |v i j| ≤ Y) (hs : ∀ i j, |s i j| ≤ Y) :
    rational_matrix_size_bound Y (2 * Fintype.card (power_series_order_ideal g) + 7) ((2 * q * q * q' : ℚ) • rel_index_bound_and_finite_cover 1 (projective_realization_bound q v) (projective_realization_bound q' s)) := by
  have e : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have e' : (q' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h_loc_23187.ne'
  have s1 : ∀ {m n : Type} {a : ℕ} {A : Matrix m n ℚ} (x : ℕ), x ≤ Y + 2 → rational_matrix_size_bound Y a A → rational_matrix_size_bound Y (1 + a) ((x : ℚ) • A) :=
    fun x hx h => rational_matrix_size_bound.smul (z := x) (by rw [pow_one, Nat.abs_cast]; exact_mod_cast hx) h
  have s2 : ∀ (m : Type) [DecidableEq m], rational_matrix_size_bound Y (2 * Fintype.card (power_series_order_ideal g) + 7) ((2 * q * q * q' : ℚ) • (1 : Matrix m m ℚ)) :=
    fun m _ => by
      simpa only [mul_smul, Nat.cast_ofNat] using
        (s1 2 (by omega) (s1 q (by omega) (s1 q (by omega) (s1 q' (by omega) rational_matrix_size_bound.tendsto_of_flat_valuation_transfer)))).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega)
  have mul_vec_eq_zero_of_det_ne_zero : rational_matrix_size_bound Y 4 ((2 * q * q * q' : ℚ) • projective_realization_bound q v) := by
    convert s1 2 (by omega) (s1 q (by omega) (s1 q' (by omega) (rational_matrix_size_bound.int wed_100))) using 1
    simp only [projective_realization_bound, smul_smul]
    congr 1
    push_cast
    field_simp
  refine rational_matrix_size_bound.eval_sum_elim_eq_algebra_map_mul _ (s2 _) (mul_vec_eq_zero_of_det_ne_zero.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega)) ?_ ?_ (s2 _) (s2 _)
  · rw [Matrix.mul_one, smul_neg, ← Matrix.smul_mul, ← transpose_smul]
    exact (mul_vec_eq_zero_of_det_ne_zero.trdeg_of_independent_coordinate_polynomials.mul (rational_matrix_size_bound.J g)).exi_106.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega)
  · convert ((s1 2 (by omega) (s1 q (by omega) (s1 q (by omega) (rational_matrix_size_bound.int hs)))).mono
      (by omega : _ ≤ 2 * Fintype.card (power_series_order_ideal g) + 5)).add
        ((s1 q' (by omega) (((rational_matrix_size_bound.int wed_100).trdeg_of_independent_coordinate_polynomials.mul (rational_matrix_size_bound.J g)).mul (rational_matrix_size_bound.int wed_100))).exi_106.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega)) using 1
    · omega
    · simp only [projective_realization_bound, smul_sub, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sub_eq_add_neg]
      congr 2 <;> push_cast <;> field_simp
end

theorem exists_bounded_spanning_family {m n : Type} [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {X : ℕ} (h : finite_index_span_condition U X) :
    ∃ f : Fin (Module.finrank ℚ (Matrix m n ℚ)) → Matrix m n ℚ, (∀ i, f i ∈ U ∧ rational_matrix_size_bound X 1 (f i)) ∧
      ∀ w ∈ U, ∃ x : _ → ℚ, ∑ i, x i • f i = w := by
  obtain ⟨f, h1, h2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ
    {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ X) ∧ B.map (Int.cast : ℤ → ℚ) = A}
  refine ⟨fun i => if h : i.1 < _ then f ⟨i, h⟩ else 0, fun i => ?_, fun w hw =>
    (Submodule.mem_span_range_iff_exists_fun ℚ).1 (Submodule.span_mono ?_ (h2.ge (h hw)))⟩
  · dsimp only
    split_ifs with hi
    · obtain ⟨h3, B, h4, h5⟩ := h1 ⟨i, hi⟩
      exact ⟨h3, h5 ▸ rational_matrix_size_bound.int h4⟩
    · exact ⟨U.zero_mem, rational_matrix_size_bound.exists_bounded_local_ideal_expansion⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨⟨i, i.2.trans_le (Submodule.finrank_le _)⟩, dif_pos i.2⟩
theorem map_span_mem_1 {V M : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup M] [Module ℚ M] (W : Submodule ℚ M) (f : V → M)
    (hf : ∀ x y (t : ℚ), f x + t • f y = f (x + t • y)) {s : Set V} (h : ∀ x ∈ s, f x ∈ W) :
    ∀ x ∈ Submodule.span ℚ s, f x ∈ W := fun x hx => by
  have h0 : f 0 = 0 := by simpa using hf 0 0 1
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact h0 ▸ W.zero_mem
  | add x y _ _ hx hy => simpa only [hf, one_smul ℚ y] using W.add_mem hx (W.smul_mem 1 hy)
  | smul t x _ hx =>
    have := hf 0 x t
    rw [h0, zero_add, zero_add] at this
    exact this ▸ W.smul_mem t hx
theorem kernel_le_span_bounded_integer_vectors (exists_bounded_integral_solution : annihilator_continuity_condition_1) (κ : Type) [Fintype κ] (k : ℕ) : ∃ c, ∀ (ε : Type) (X : ℕ) (A : Matrix ε κ ℚ), rational_matrix_size_bound X k A →
    ∀ x, A *ᵥ x = 0 → x ∈ Submodule.span ℚ {y | A *ᵥ y = 0 ∧ ∀ i, ∃ z : ℤ, |z| ≤ (X + 2) ^ c ∧ (z : ℚ) = y i} := by
  obtain ⟨e, he⟩ := exists_bounded_integral_solution κ
  refine ⟨(k + 2) * e, fun ε X A hA x hx => ?_⟩
  choose B h1 h2 using hA
  refine Submodule.span_mono ?_ ((he ε ((X + 2) ^ k) B 0 fun i => ⟨abs_zero.trans_le (Int.natCast_nonneg _),
    fun j => by exact_mod_cast h1 i j⟩).1 x
    fun i => by simp only [h2]; exact congrFun hx i)
  rintro _ ⟨z, h3, h4, rfl⟩
  refine ⟨funext fun i => ?_, fun i => ⟨z i, (h3 i).trans ?_, rfl⟩⟩
  · simp only [mulVec, dotProduct, ← h2, Pi.zero_apply]
    exact_mod_cast h4 i
  · rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ e
    have h5 : (1 : ℤ) ≤ (X + 2) ^ k := one_le_pow₀ (by omega)
    have abv_100 : (3 : ℤ) ≤ (X + 2) ^ 2 := by nlinarith [Int.natCast_nonneg X]
    push_cast
    rw [pow_add]
    nlinarith
def exists_uniform_cone_exponent {g r m n : ℕ} (β : Fin m → upper_half_plane_relation g ℚ) (ω : Fin n → is_admissible_matrix.is_projective_tensor_power g r ℚ) :
    Matrix ((power_series_order_ideal g × power_series_order_ideal g) ⊕ Fin n × power_series_order_ideal g × Fin r) (Fin m ⊕ Fin n × Fin n) ℚ :=
  fromBlocks (of fun p i => ((β i)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * β i) p.1 p.2) 0 (of fun p i => (β i * ω p.1) p.2.1 p.2.2)
    (of fun p q => if p.1 = q.1 then -ω q.2 p.2.1 p.2.2 else 0)
theorem exists_integral_multiplication_coordinates {g r m n : ℕ} (β : Fin m → upper_half_plane_relation g ℚ) (ω : Fin n → is_admissible_matrix.is_projective_tensor_power g r ℚ) (z) : exists_uniform_cone_exponent β ω *ᵥ z = 0 ↔
    PlaceSpecialization (∑ i, z (.inl i) • β i) ∧ ∀ j, ∑ l, z (.inr (j, l)) • ω l = (∑ i, z (.inl i) • β i) * ω j := by
  rw [funext_iff, Sum.forall, PlaceSpecialization, ← Matrix.ext_iff, Prod.forall, Prod.forall]
  refine and_congr (forall₂_congr fun p q => Eq.congr_left ?_) (forall_congr' fun j => ?_)
  · simp only [exists_uniform_cone_exponent, mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, of_apply,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, transpose_sum, transpose_smul, Finset.sum_mul,
      Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← Finset.sum_add_distrib, ← smul_add, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, mul_comm (z _)]
  · rw [← Matrix.ext_iff, Prod.forall]
    refine forall₂_congr fun p q => ?_
    simp only [exists_uniform_cone_exponent, mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply,
      Fintype.sum_prod_type_right, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, neg_mul,
      Finset.sum_neg_distrib, Pi.zero_apply, add_neg_eq_zero, Matrix.sum_mul, Matrix.smul_mul, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, mul_comm (z _)]
    exact eq_comm
theorem stabilizer_mem_span (exists_bounded_integral_solution : annihilator_continuity_condition_1) (g r : ℕ) : ∃ c, ∀ (𝔩 : Submodule ℚ (upper_half_plane_relation g ℚ)) (U : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)) (X : ℕ),
    finite_index_span_condition 𝔩 X → finite_index_span_condition U X → ∀ a ∈ 𝔩, PlaceSpecialization a → (∀ w ∈ U, a * w ∈ U) →
      a ∈ Submodule.span ℚ {a | (a ∈ 𝔩 ∧ PlaceSpecialization a ∧ ∀ w ∈ U, a * w ∈ U) ∧ rational_matrix_size_bound X c a} := by
  obtain ⟨c, hc⟩ := kernel_le_span_bounded_integer_vectors exists_bounded_integral_solution (Fin (Module.finrank ℚ (upper_half_plane_relation g ℚ)) ⊕
    Fin (Module.finrank ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)) × Fin (Module.finrank ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ))) (Fintype.card (power_series_order_ideal g) + 3)
  refine ⟨Fintype.card (Fin (Module.finrank ℚ (upper_half_plane_relation g ℚ))) + (c + 1), fun 𝔩 U X h1 h2 a ha h3 h4 => ?_⟩
  obtain ⟨β, hβ, hβ'⟩ := exists_bounded_spanning_family h1
  obtain ⟨ω, hω, h_loc_10146⟩ := exists_bounded_spanning_family h2
  obtain ⟨x, rfl⟩ := hβ' a ha
  choose y hy using fun j => h_loc_10146 _ (h4 _ (hω j).1)
  have hA := exists_integral_multiplication_coordinates β ω
  refine map_span_mem_1 _ (fun z : _ ⊕ _ × _ → ℚ => ∑ i, z (.inl i) • β i) (fun z z' t => by
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, add_smul, smul_assoc]) ?_
    (Sum.elim x fun q => y q.1 q.2) (hc _ X (exists_uniform_cone_exponent β ω) ?_ _ ((hA _).2 ⟨h3, hy⟩))
  · rintro z ⟨h5, abv_100⟩
    obtain ⟨h7, h_loc_9582⟩ := (hA z).1 h5
    refine Submodule.subset_span ⟨⟨𝔩.sum_mem fun i _ => 𝔩.smul_mem _ (hβ i).1, h7, fun w hw => ?_⟩, rational_matrix_size_bound.pol_100 fun i => ?_⟩
    · obtain ⟨t, rfl⟩ := h_loc_10146 w hw
      rw [Matrix.mul_sum]
      refine U.sum_mem fun j _ => ?_
      rw [Matrix.mul_smul, ← h_loc_9582]
      exact U.smul_mem _ (U.sum_mem fun l _ => U.smul_mem _ (hω l).1)
    · obtain ⟨u, h_loc_102, e⟩ := abv_100 (.inl i)
      exact e ▸ rational_matrix_size_bound.smul h_loc_102 (hβ i).2
  · rintro (p | p) (i | q)
    · exact (((hβ i).2.trdeg_of_independent_coordinate_polynomials.mul (rational_matrix_size_bound.J g)).add ((rational_matrix_size_bound.J g).mul (hβ i).2)).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega) p.1 p.2
    · exact rational_matrix_size_bound.exists_bounded_local_ideal_expansion p q
    · exact ((hβ i).2.mul (hω p.1).2).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega) p.2.1 p.2.2
    · change ∃ z : ℤ, _ ∧ _ = if p.1 = q.1 then -ω q.2 p.2.1 p.2.2 else 0
      split_ifs
      exacts [(hω _).2.exi_106.mono (by omega) _ _, rational_matrix_size_bound.exists_bounded_local_ideal_expansion p q]

theorem projective_realization_neg {m n : Type} (q : ℕ) (z : Matrix m n ℤ) : projective_realization_bound q (-z) = -projective_realization_bound q z := by
  ext
  simp [projective_realization_bound]

theorem submodule_of_analytic_continuation (exists_bounded_integral_solution : annihilator_continuity_condition_1) (m1 : block_coordinate_linearity_and_recovery) (dot_product_singleton_words : matrix_translation_half_bound) : finite_index_span_of_specializations := by
  intro g r
  obtain ⟨c, hc⟩ := stabilizer_mem_span exists_bounded_integral_solution g r
  refine ⟨Fintype.card (power_series_order_ideal (g + r)) + (Fintype.card (power_series_order_ideal (g + r)) + (2 * Fintype.card (power_series_order_ideal g) + 7 + (Fintype.card (power_series_order_ideal g) + c + 1)) +
    (2 * Fintype.card (power_series_order_ideal g) + 7)), fun 𝔩 𝔢 U L X q q' v₀ s₀ 𝔥 h1 h2 h3 h4 h5 abv_100 h7 h_loc_9582 h_loc_102 hlo_156 _ h A hA => ?_⟩
  have g1 := rational_matrix_size_bound.rel_index_bound_and_finite_cover h5 abv_100 h7 h_loc_9582 h_loc_102 hlo_156
  have g2 := rational_matrix_size_bound.rel_index_bound_and_finite_cover (v := -v₀) (s := -s₀) h5 abv_100 h7 h_loc_9582 (by simpa using h_loc_102) (by simpa using hlo_156)
  have e1 : rel_index_bound_and_finite_cover 1 (projective_realization_bound q v₀) (projective_realization_bound q' s₀) * rel_index_bound_and_finite_cover 1 (projective_realization_bound q (-v₀)) (projective_realization_bound q' (-s₀)) = 1 := by
    rw [(((dot_product_singleton_words g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, ← ((dot_product_singleton_words g r).1 ℚ).2.1]
    simp [projective_realization_neg, bilinear_operation_bound]
  rw [inv_eq_right_inv e1] at h
  generalize rel_index_bound_and_finite_cover 1 (projective_realization_bound q v₀) (projective_realization_bound q' s₀) = G at *
  generalize rel_index_bound_and_finite_cover 1 (projective_realization_bound q (-v₀)) (projective_realization_bound q' (-s₀)) = G' at *
  have e2 : G' * G = 1 := mul_eq_one_comm.1 e1
  have d0 : (2 * q * q * q' : ℚ) ≠ 0 := by positivity
  generalize hW : Submodule.span ℚ (_ : Set (upper_half_plane_relation (g + r) ℚ)) = W
  clear h5 abv_100 h7 h_loc_9582 h_loc_102 hlo_156 exists_bounded_integral_solution dot_product_singleton_words
  have lin : ∀ (t t' u : ℚ) a a' (v v' : is_admissible_matrix.is_projective_tensor_power g r ℚ) S S', G' * bounded_aeval_of_common_denominator t a v S * G + u • (G' * bounded_aeval_of_common_denominator t' a' v' S' * G) =
      G' * bounded_aeval_of_common_denominator (t + u * t') (a + u • a') (v + u • v') (S + u • S') * G := fun t t' u a a' v v' S S' => by
    rw [← ((m1 g r).1 ℚ t t' u a a' v v' S S').1, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  have base : ∀ (t : ℤ) (a : upper_half_plane_relation g ℚ), ∀ v ∈ U, ∀ S ∈ L, |t| ≤ 1 → (a ∈ 𝔩 ⊔ 𝔢 ∧ PlaceSpecialization a ∧ ∀ w ∈ U, a * w ∈ U) → rational_matrix_size_bound X c a → rational_matrix_size_bound X 1 v →
      rational_matrix_size_bound X 1 S → G' * bounded_aeval_of_common_denominator (t : ℚ) a v S * G ∈ W := fun t a v wed_100 S hS ht ha evr_100 blm_100 def_100 => by
    have par_102 : rational_matrix_size_bound X (Fintype.card (power_series_order_ideal g) + c + 1) ((1 : ℚ) • bounded_aeval_of_common_denominator (t : ℚ) a v S) := by
      refine rational_matrix_size_bound.eval_sum_elim_eq_algebra_map_mul 1 ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [one_smul]
      exacts [evr_100.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), blm_100.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), (blm_100.trdeg_of_independent_coordinate_polynomials.mul (rational_matrix_size_bound.J g)).exi_106.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), def_100.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega),
        by rw [neg_smul]; exact (rational_matrix_size_bound.smul (a := 0) ht rational_matrix_size_bound.tendsto_of_flat_valuation_transfer).exi_106.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), (rational_matrix_size_bound.smul (a := 0) ht rational_matrix_size_bound.tendsto_of_flat_valuation_transfer).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega)]
    choose B auxiliary_height_bound polynomial_matrix_data_1 using (g2.mul par_102).mul g1
    rw [one_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm] at polynomial_matrix_data_1
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 ha.1
    rw [← W.smul_mem_iff d0, ← W.smul_mem_iff d0, ← hW]
    refine Submodule.subset_span ⟨Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ((h _).2
      ⟨t, _, v, wed_100, S, hS, ?_, ha.2.1, ⟨x, hx, by rwa [add_sub_cancel_left]⟩, ha.2.2⟩)), of B,
      fun i j => by exact_mod_cast auxiliary_height_bound i j, Matrix.ext polynomial_matrix_data_1⟩
    rw [← mul_assoc, ← mul_assoc, e1, one_mul, mul_assoc, e1, mul_one]
  have z0 : (0 : upper_half_plane_relation g ℚ) ∈ 𝔩 ⊔ 𝔢 ∧ PlaceSpecialization (0 : upper_half_plane_relation g ℚ) ∧ ∀ w ∈ U, (0 : upper_half_plane_relation g ℚ) * w ∈ U :=
    ⟨zero_mem _, by simp [PlaceSpecialization], fun w _ => by simp⟩
  obtain ⟨t, a, v, wed_100, S, hS, e, p1, ⟨b, hb, p2⟩, projection_eq_of_bracket_eq_zero⟩ := (h A).1 hA
  have tez_100 := map_span_mem_1 W (fun a => G' * bounded_aeval_of_common_denominator 0 a (0 : is_admissible_matrix.is_projective_tensor_power g r ℚ) 0 * G) (fun x y u => by simp [lin])
    (fun x hx => by simpa using base 0 x 0 U.zero_mem 0 L.zero_mem (by simp) hx.1 hx.2 rational_matrix_size_bound.exists_bounded_local_ideal_expansion rational_matrix_size_bound.exists_bounded_local_ideal_expansion) a
    (hc (𝔩 ⊔ 𝔢) U X (sup_le (le_trans h1 (Submodule.span_mono fun x hx => And.intro (Submodule.mem_sup_left hx.1) hx.2))
      (le_trans h2 (Submodule.span_mono fun x hx => And.intro (Submodule.mem_sup_right hx.1) hx.2))) h3 a
      (Submodule.mem_sup.2 ⟨b, hb, _, p2, add_sub_cancel _ _⟩) p1 projection_eq_of_bracket_eq_zero)
  have twm_100 := map_span_mem_1 W (fun v => G' * bounded_aeval_of_common_denominator 0 0 v 0 * G) (fun x y u => by simp [lin]) (by
    rintro _ ⟨hx, B, hB, rfl⟩
    simpa using base 0 0 _ hx 0 L.zero_mem (by simp) z0 rational_matrix_size_bound.exists_bounded_local_ideal_expansion (rational_matrix_size_bound.int hB) rational_matrix_size_bound.exists_bounded_local_ideal_expansion) v (h3 wed_100)
  have analytic_tensor_entry := map_span_mem_1 W (fun S => G' * bounded_aeval_of_common_denominator 0 0 (0 : is_admissible_matrix.is_projective_tensor_power g r ℚ) S * G) (fun x y u => by simp [lin]) (by
    rintro _ ⟨hx, B, hB, rfl⟩
    simpa using base 0 0 0 U.zero_mem _ hx (by simp) z0 rational_matrix_size_bound.exists_bounded_local_ideal_expansion rational_matrix_size_bound.exists_bounded_local_ideal_expansion (rational_matrix_size_bound.int hB)) S (h4 hS)
  have := W.add_mem (W.add_mem (W.add_mem tez_100 (W.smul_mem 1 twm_100)) (W.smul_mem 1 analytic_tensor_entry))
    (W.smul_mem t (base 1 0 0 U.zero_mem 0 L.zero_mem (by simp) z0 rational_matrix_size_bound.exists_bounded_local_ideal_expansion rational_matrix_size_bound.exists_bounded_local_ideal_expansion rational_matrix_size_bound.exists_bounded_local_ideal_expansion))
  simp only [lin] at this
  simp only [mul_zero, add_zero, zero_add, smul_zero, one_smul, Int.cast_one, mul_one, ← e] at this
  rwa [← mul_assoc, ← mul_assoc, e2, one_mul, mul_assoc, e2, mul_one] at this

end is_admissible_matrix.complex_span_of_rational_vectors
