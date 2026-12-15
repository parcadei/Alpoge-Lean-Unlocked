module
public import P.SummableNormThetaDerivative_M50379
public import P.ExistsSurjectiveResidueMap_M44222

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

private theorem has_sum_finite_product {β : Type*} (n : ℕ) (f : Fin n → β → ℂ)
    (hf : ∀ i, Summable fun b => ‖f i b‖) :
    HasSum (fun x : Fin n → β => ∏ i, f i (x i)) (∏ i, ∑' b, f i b) ∧
      Summable fun x : Fin n → β => ‖∏ i, f i (x i)‖ := by
  induction n with
  | zero =>
    simp only [Fin.prod_univ_zero, norm_one]
    exact ⟨hasSum_unique (fun _ : Fin 0 → β => (1 : ℂ)),
      (hasSum_unique (fun _ : Fin 0 → β => (1 : ℝ))).summable⟩
  | succ n hn =>
    obtain ⟨ih, h_arg_8346⟩ := hn (fun i => f i.succ) fun i => hf i.succ
    have h0 : Summable fun b => ‖f 0 b‖ := hf 0
    have hh : HasSum (fun p : β × (Fin n → β) => f 0 p.1 * ∏ i, f i.succ (p.2 i))
        (∏ i, ∑' b, f i b) := by
      rw [Fin.prod_univ_succ, ← ih.tsum_eq, tsum_mul_tsum_of_summable_norm h0 h_arg_8346]
      exact (summable_mul_of_summable_norm h0 h_arg_8346).hasSum
    have hs := Summable.mul_norm h0 h_arg_8346
    let e : β × (Fin n → β) ≃ (Fin (n + 1) → β) := Fin.consEquiv fun _ => β
    have height_bound_prod : ∀ p : β × (Fin n → β), ∏ i, f i (e p i) = f 0 p.1 * ∏ i, f i.succ (p.2 i) :=
      fun p => Fin.prod_univ_succ _
    have h_loc_24996 : (fun x : Fin (n + 1) → β => ∏ i, f i (x i)) ∘ e =
        fun p => f 0 p.1 * ∏ i, f i.succ (p.2 i) := funext height_bound_prod
    have hnorm : (fun x : Fin (n + 1) → β => ‖∏ i, f i (x i)‖) ∘ e =
        fun p => ‖f 0 p.1 * ∏ i, f i.succ (p.2 i)‖ := funext fun p => congrArg norm (height_bound_prod p)
    exact ⟨e.hasSum_iff.mp (h_loc_24996 ▸ hh), e.summable_iff.mp (hnorm ▸ hs)⟩

private def period_pairing {m : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (c V : Fin m → Fin g → ℂ) : ℂ :=
  Real.pi * I * ∑ i, V i ⬝ᵥ τ *ᵥ V i + 2 * Real.pi * I * ∑ i, V i ⬝ᵥ c i -
    Real.pi * I * ((m : ℂ)⁻¹ * ((∑ i, V i) ⬝ᵥ τ *ᵥ ∑ i, V i))

private theorem theta_term_rescale {m : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : Fin m → Fin g → ℂ) (v : Fin m → Fin g → ℝ) :
    ∏ i, theta_series_lattice_term τ (fun j => z j + c i j) (v i) =
      exp (period_pairing τ c fun i j => (v i j : ℂ)) *
        theta_series_lattice_term ((m : ℂ)⁻¹ • τ) z fun j => ∑ i, v i j := by
  have hW : (fun j => ((∑ i, v i j : ℝ) : ℂ)) = ∑ i, fun j => (v i j : ℂ) := by
    funext j
    simp [Finset.sum_apply]
  have hz : ∀ i, (fun j => z j + c i j) = z + c i := fun i => rfl
  simp only [theta_series_lattice_term, ← Complex.exp_sum, ← Complex.exp_add, hW, hz]
  congr 1
  unfold period_pairing
  simp only [dotProduct_add, mul_add, Finset.sum_add_distrib, smul_mulVec, dotProduct_smul, smul_eq_mul,
    sum_dotProduct, ← Finset.mul_sum]
  ring

private theorem theta_exponent_translate_1 {m : ℕ} (hm : m ≠ 0) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c V W : Fin m → Fin g → ℂ) (P : Fin g → ℂ) (hW : ∀ i, W i = V i + P) :
    period_pairing τ c W = period_pairing τ c V + 2 * Real.pi * I * ∑ i, P ⬝ᵥ c i := by
  have parabolic_automorphism_and_mul_inv : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hS : ∑ i, W i = ∑ i, V i + (m : ℂ) • P := by
    simp only [hW, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_smul_eq_nsmul]
  have hQ : ∑ i, W i ⬝ᵥ τ *ᵥ W i = ∑ i, V i ⬝ᵥ τ *ᵥ V i + (∑ i, V i) ⬝ᵥ τ *ᵥ P +
      P ⬝ᵥ τ *ᵥ (∑ i, V i) + (m : ℂ) * (P ⬝ᵥ τ *ᵥ P) := by
    simp only [hW, add_dotProduct, dotProduct_add, mulVec_add, Finset.sum_add_distrib, sum_dotProduct,
      dotProduct_sum, mulVec_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hC : ∑ i, W i ⬝ᵥ c i = ∑ i, V i ⬝ᵥ c i + ∑ i, P ⬝ᵥ c i := by
    simp only [hW, add_dotProduct, Finset.sum_add_distrib]
  unfold period_pairing
  rw [hS, hQ, hC]
  simp only [add_dotProduct, dotProduct_add, mulVec_add, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  field_simp
  ring

private def combine_integer_vectors {m M : ℕ} (β : Fin m → Der_100 g M) (x : Fin m → Fin g → ℤ) : Fin g → ℤ :=
  fun j => ∑ i, ((M : ℤ) * x i j + ((β i).1 j : ℕ))

private def shift_integer_matrix {m : ℕ} (M : ℕ) (x : Fin m → Fin g → ℤ) (k : Fin g → ℤ) : Fin m → Fin g → ℤ :=
  fun i j => x i j + M * k j

private def shifted_frame_vector {m M : ℕ} (β : Fin m → Der_100 g M) (x : Fin m → Fin g → ℤ) (i : Fin m) :
    Fin g → ℝ :=
  fun j => (x i j : ℝ) + (((β i).1 j : ℕ) : ℝ) / M

private def derivation_vector {m M : ℕ} (β : Fin m → Der_100 g M) (i : Fin m) : Fin g → ℂ :=
  fun j => (((β i).2 j : ℕ) : ℂ) / M

private def theta_lattice_term_2 {m M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (β : Fin m → Der_100 g M)
    (x : Fin m → Fin g → ℤ) : ℂ :=
  exp (period_pairing τ (derivation_vector β) fun i j => (shifted_frame_vector β x i j : ℂ))

private theorem combine_vectors_div {m M : ℕ} (hM : 0 < M) (β : Fin m → Der_100 g M)
    (x : Fin m → Fin g → ℤ) (j : Fin g) : ∑ i, shifted_frame_vector β x i j = (combine_integer_vectors β x j : ℝ) / M := by
  have hMr : (M : ℝ) ≠ 0 := by positivity
  simp only [shifted_frame_vector, combine_integer_vectors]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp

private theorem combine_integer_vectors_shift {m M : ℕ} (β : Fin m → Der_100 g M) (x : Fin m → Fin g → ℤ)
    (k : Fin g → ℤ) (j : Fin g) :
    combine_integer_vectors β (shift_integer_matrix M x k) j = combine_integer_vectors β x j + ((m * M ^ 2 : ℕ) : ℤ) * k j := by
  have h : ∀ i, (M : ℤ) * (x i j + M * k j) + ((β i).1 j : ℕ) =
      ((M : ℤ) * x i j + ((β i).1 j : ℕ)) + M * M * k j := fun i => by ring
  simp only [combine_integer_vectors, shift_integer_matrix, h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

private theorem theta_matrix_shift {m M : ℕ} (hm : 0 < m) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ)
    (β : Fin m → Der_100 g M) (x : Fin m → Fin g → ℤ) (k : Fin g → ℤ) :
    theta_lattice_term_2 τ β (shift_integer_matrix M x k) = theta_lattice_term_2 τ β x := by
  have h_loc_10337 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hint : ∑ i, (fun j => (M : ℂ) * k j) ⬝ᵥ derivation_vector β i =
      ((∑ i, ∑ j, k j * ((β i).2 j : ℕ) : ℤ) : ℂ) := by
    simp only [dotProduct, derivation_vector]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    field_simp
  unfold theta_lattice_term_2
  rw [theta_exponent_translate_1 hm.ne' τ (derivation_vector β) (fun i j => (shifted_frame_vector β x i j : ℂ)) _
    (fun j => (M : ℂ) * k j) fun i => ?_]
  · rw [hint, Complex.exp_add, mul_comm (2 * (Real.pi : ℂ) * I), Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · funext j
    simp only [shifted_frame_vector, shift_integer_matrix, Pi.add_apply]
    push_cast
    ring

private def integer_residue {N : ℕ} (hN : 0 < N) (x : ℤ) : Fin N :=
  ⟨(x % N).toNat, by
    have h1 := Int.emod_nonneg x (by omega : (N : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos x (by omega : (0 : ℤ) < N)
    generalize x % (N : ℤ) = r at h1 h2 ⊢
    omega⟩

private theorem cast_residue_eq_cast_mod {N : ℕ} (hN : 0 < N) (x : ℤ) : ((integer_residue hN x : ℕ) : ℤ) = x % N :=
  Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))

private theorem add_mul_emod {N : ℕ} (u : Fin N) (k : ℤ) : ((u : ℕ) + (N : ℤ) * k) % N = (u : ℕ) := by
  rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast u.2)]

private theorem add_mul_ediv {N : ℕ} (u : Fin N) (k : ℤ) : ((u : ℕ) + (N : ℤ) * k) / N = k := by
  have hN : (N : ℤ) ≠ 0 := by
    have := u.pos
    omega
  rw [Int.add_mul_ediv_left _ _ hN, Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast u.2), zero_add]

private def integer_fiber_equiv {m M : ℕ} (hN : 0 < m * M ^ 2) (β : Fin m → Der_100 g M)
    (u : Fin g → Fin (m * M ^ 2)) :
    {x // combine_integer_vectors β x = fun j => ((u j : ℕ) : ℤ)} × (Fin g → ℤ) ≃
      ((fun x j => integer_residue hN (combine_integer_vectors β x j)) ⁻¹' {u} : Set (Fin m → Fin g → ℤ)) where
  toFun p := ⟨shift_integer_matrix M p.1.1 p.2, by
    refine Set.mem_preimage.2 (Set.mem_singleton_iff.2 (funext fun j => Fin.ext ?_))
    have h : ((integer_residue hN (combine_integer_vectors β (shift_integer_matrix M p.1.1 p.2) j) : ℕ) : ℤ) = ((u j : ℕ) : ℤ) := by
      rw [cast_residue_eq_cast_mod, combine_integer_vectors_shift, congrFun p.1.2 j]
      exact add_mul_emod (u j) (p.2 j)
    exact_mod_cast h⟩
  invFun x := (⟨shift_integer_matrix M x.1 (fun j => -(combine_integer_vectors β x.1 j / (m * M ^ 2 : ℕ))), by
      funext j
      have hx : (fun j => integer_residue hN (combine_integer_vectors β x.1 j)) = u := x.2
      rw [combine_integer_vectors_shift, ← congrFun hx j, cast_residue_eq_cast_mod, Int.emod_def]
      ring⟩,
    fun j => combine_integer_vectors β x.1 j / (m * M ^ 2 : ℕ))
  left_inv p := by
    obtain ⟨⟨x, hx⟩, k⟩ := p
    have hq : ∀ j, combine_integer_vectors β (shift_integer_matrix M x k) j / (m * M ^ 2 : ℕ) = k j := fun j => by
      rw [combine_integer_vectors_shift, congrFun hx j]
      exact add_mul_ediv (u j) (k j)
    refine Prod.ext (Subtype.ext ?_) (funext hq)
    funext i j
    simp only [shift_integer_matrix, hq]
    ring
  right_inv x := Subtype.ext (by
    funext i j
    simp only [shift_integer_matrix]
    ring)

private theorem siegel_inv_smul {m : ℕ} (hm : 0 < m) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) :
    Siegel_1 ((m : ℂ)⁻¹ • τ) := by
  have hc : (m : ℂ)⁻¹ = (((m : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have is_unit_of_matrix_base_change : ((m : ℂ)⁻¹ • τ).map Complex.im = (m : ℝ)⁻¹ • τ.map Complex.im := by
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, hc, smul_eq_mul,
      Complex.im_ofReal_mul, smul_eq_mul]
  refine ⟨hτ.1.smul _, ?_⟩
  rw [is_unit_of_matrix_base_change]
  exact hτ.2.smul (by positivity)

theorem theta_derivative_eq_sum {M m : ℕ} (hM : 0 < M) (hm : 0 < m) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel_1 τ) (β : Fin m → Der_100 g M) :
    ∃ l : (Fin g → Fin (m * M ^ 2)) → ℂ, ∀ z : Fin g → ℂ, ∏ i, theta_partial_derivative 0 M τ z (β i) =
      ∑ u, l u * theta_derivative_term_1 0 (m * M) ((m : ℂ)⁻¹ • τ) (fun j => ((u j : ℕ) : ℝ) / M) z := by
  classical
  have hN : 0 < m * M ^ 2 := by positivity
  refine ⟨fun u => ∑' x : {x // combine_integer_vectors β x = fun j => ((u j : ℕ) : ℤ)}, theta_lattice_term_2 τ β x.1, fun z => ?_⟩
  have h_le_6863 := siegel_inv_smul hm hτ
  obtain ⟨hsum, hnorm⟩ := has_sum_finite_product m
    (fun i (n : Fin g → ℤ) => theta_series_lattice_term τ (fun j => z j + derivation_vector β i j)
      fun j => (n j : ℝ) + (((β i).1 j : ℕ) : ℝ) / M)
    fun i => (summable_norm_theta_derivative 0 hτ (fun j => (((β i).1 j : ℕ) : ℝ) / M)
      (fun j => z j + derivation_vector β i j)).congr fun n => by simp [weighted_degree_1]
  have hsum' : HasSum (fun x => ∏ i, theta_series_lattice_term τ (fun j => z j + derivation_vector β i j) (shifted_frame_vector β x i))
      (∏ i, ∑' n : Fin g → ℤ, theta_series_lattice_term τ (fun j => z j + derivation_vector β i j)
        fun j => (n j : ℝ) + (((β i).1 j : ℕ) : ℝ) / M) := hsum
  have h_le_6664 : Summable fun x =>
      ‖∏ i, theta_series_lattice_term τ (fun j => z j + derivation_vector β i j) (shifted_frame_vector β x i)‖ := hnorm
  have hA : ∀ x, ∏ i, theta_series_lattice_term τ (fun j => z j + derivation_vector β i j) (shifted_frame_vector β x i) =
      theta_lattice_term_2 τ β x * theta_series_lattice_term ((m : ℂ)⁻¹ • τ) z fun j => (combine_integer_vectors β x j : ℝ) / M := fun x => by
    rw [theta_term_rescale]
    congr 2
    funext j
    exact combine_vectors_div hM β x j
  have hL : ∏ i, theta_partial_derivative 0 M τ z (β i) = ∏ i, ∑' n : Fin g → ℤ,
      theta_series_lattice_term τ (fun j => z j + derivation_vector β i j) fun j => (n j : ℝ) + (((β i).1 j : ℕ) : ℝ) / M := by
    simp only [theta_partial_derivative, theta_multiderivative_term, weighted_degree_1, Multiset.map_zero, Multiset.prod_zero, one_mul,
      derivation_vector]
  rw [hL, (hsum'.tsum_fiberwise fun x j => integer_residue hN (combine_integer_vectors β x j)).unique (hasSum_fintype _)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← (integer_fiber_equiv hN β u).tsum_eq]
  have hT : Summable fun k : Fin g → ℤ =>
      ‖theta_series_lattice_term ((m : ℂ)⁻¹ • τ) z fun j => ((u j : ℕ) : ℝ) / M + ((m * M : ℕ) : ℝ) * k j‖ :=
    (theta_term_coset_expansion 0 (by positivity : 0 < m * M) h_le_6863 (fun j => ((u j : ℕ) : ℝ) / M) z).congr fun k => by
      simp [weighted_degree_1]
  have eva_108 : theta_series_lattice_term ((m : ℂ)⁻¹ • τ) z (fun j => ((u j : ℕ) : ℝ) / M) ≠ 0 := Complex.exp_ne_zero _
  have hG : Summable fun x : {x // combine_integer_vectors β x = fun j => ((u j : ℕ) : ℤ)} => ‖theta_lattice_term_2 τ β x.1‖ := by
    refine ((h_le_6664.comp_injective Subtype.val_injective).div_const
      ‖theta_series_lattice_term ((m : ℂ)⁻¹ • τ) z fun j => ((u j : ℕ) : ℝ) / M‖).congr fun x => ?_
    have hx : (fun j => (combine_integer_vectors β x.1 j : ℝ) / M) = fun j => ((u j : ℕ) : ℝ) / M := by
      funext j
      rw [congrFun x.2 j]
      push_cast
      rfl
    simp only [Function.comp_apply, hA, hx, norm_mul]
    rw [mul_div_assoc, div_self (norm_ne_zero_iff.2 eva_108), mul_one]
  unfold theta_derivative_term_1
  simp only [weighted_degree_1, Multiset.map_zero, Multiset.prod_zero, one_mul]
  rw [tsum_mul_tsum_of_summable_norm hG hT]
  refine tsum_congr fun p => ?_
  show ∏ i, theta_series_lattice_term τ (fun j => z j + derivation_vector β i j) (shifted_frame_vector β (shift_integer_matrix M p.1.1 p.2) i) = _
  rw [hA, theta_matrix_shift hm hM]
  congr 2
  funext j
  rw [combine_integer_vectors_shift, congrFun p.1.2 j]
  have hMr : (M : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

end w_arith.AbelianHeights_1
