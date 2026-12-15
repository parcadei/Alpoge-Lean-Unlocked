import P.LieRepresentationOfAdjointGeneration_M84997
import P.ExistsBoundedEliminantOfInvariantFamil_M35441
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.number_field_prime_condition_16
open Matrix Complex MvPolynomial
variable {g : ℕ} {N : ℕ} {σ : ℂ ≃+* ℂ}

def block_sum_equiv (N : ℕ) (τ : WittCoordinateLift g) (G : Matrix (Fin g) (Fin g) ℤ) : ℂ := ex ((com_124 G * τ).trace / (2 * N ^ 2))
theorem block_factor_add (τ : WittCoordinateLift g) (G G' : Matrix (Fin g) (Fin g) ℤ) : block_sum_equiv N τ (G + G') = block_sum_equiv N τ G * block_sum_equiv N τ G' := by
  simp [block_sum_equiv, add_mul, add_div, determinant_product_equations_add]
def is_conjugate_at_level (N : ℕ) (σ : ℂ ≃+* ℂ) (F F' : WittCoordinateLift g → ℂ) : Prop :=
  ∃ (Ξ : Type) (G : Ξ → Matrix (Fin g) (Fin g) ℤ) (b : Ξ → ℂ), (∀ ξ, 0 ≤ (G ξ).trace ∧ (G ξ).IsSymm) ∧
    (∀ C : ℤ, {ξ | (G ξ).trace ≤ C}.Finite) ∧ ∀ τ ∈ exi_130 g,
      HasSum (fun ξ => b ξ * block_sum_equiv N τ (G ξ)) (F τ) ∧ HasSum (fun ξ => σ (b ξ) * block_sum_equiv N τ (G ξ)) (F' τ)
theorem scalar_conjugate_at_level (c : ℂ) : is_conjugate_at_level (g := g) N σ (fun _ => c) (fun _ => σ c) :=
  ⟨Unit, fun _ => 0, fun _ => c, by simp, fun _ => Set.toFinite _, fun τ _ => by
    simpa [block_sum_equiv, ex_zero_2] using And.intro (hasSum_fintype fun _ : Unit => c) (hasSum_fintype fun _ : Unit => σ c)⟩
theorem is_conjugate_at_level.add {F F' H H' : WittCoordinateLift g → ℂ} (h : is_conjugate_at_level N σ F F') (h' : is_conjugate_at_level N σ H H') :
    is_conjugate_at_level N σ (fun τ => F τ + H τ) (fun τ => F' τ + H' τ) := by
  obtain ⟨Ξ, G, b, a1, a2, a3⟩ := h
  obtain ⟨h_arg_3910, G', b', evr_100, blm_100, def_100⟩ := h'
  refine ⟨Ξ ⊕ h_arg_3910, Sum.elim G G', Sum.elim b b', by rintro (ξ | ξ) <;> simp [a1, evr_100], fun C => ?_, fun τ hτ =>
    ⟨HasSum.sum (a3 τ hτ).1 (def_100 τ hτ).1, HasSum.sum (a3 τ hτ).2 (def_100 τ hτ).2⟩⟩
  refine (((a2 C).image .inl).union ((blm_100 C).image .inr)).subset ?_
  rintro (ξ | ξ) h
  exacts [Or.inl ⟨ξ, h, rfl⟩, Or.inr ⟨ξ, h, rfl⟩]
theorem has_sum_congr {Ξ : Type} {f f' : Ξ → ℂ} {a : ℂ} (h : HasSum f a) (e : ∀ ξ, f ξ = f' ξ) : HasSum f' a :=
  (_root_.funext e : f = f') ▸ h
theorem mul_mem_finite_place_sum {Ξ h_arg_3910 : Type} {f : Ξ → ℂ} {f' : h_arg_3910 → ℂ} {a a' : ℂ} (h : HasSum f a) (h' : HasSum f' a') :
    HasSum (fun p : Ξ × h_arg_3910 => f p.1 * f' p.2) (a * a') :=
  h.mul h' (summable_mul_of_summable_norm h.summable.norm h'.summable.norm)
theorem is_conjugate_at_level.mul {F F' H H' : WittCoordinateLift g → ℂ} (h : is_conjugate_at_level N σ F F') (h' : is_conjugate_at_level N σ H H') :
    is_conjugate_at_level N σ (fun τ => F τ * H τ) (fun τ => F' τ * H' τ) := by
  obtain ⟨Ξ, G, b, a1, a2, a3⟩ := h
  obtain ⟨h_arg_3910, G', b', evr_100, blm_100, def_100⟩ := h'
  refine ⟨Ξ × h_arg_3910, fun p => G p.1 + G' p.2, fun p => b p.1 * b' p.2, fun p => ⟨?_, (a1 _).2.add (evr_100 _).2⟩,
    fun C => ((a2 C).prod (blm_100 C)).subset fun p hp => ?_, fun τ hτ => ⟨?_, ?_⟩⟩
  · rw [trace_add]; exact add_nonneg (a1 _).1 (evr_100 _).1
  · have h1 : (G p.1).trace + (G' p.2).trace ≤ C := by simpa using hp
    have h2 := (a1 p.1).1
    have h3 := (evr_100 p.2).1
    exact ⟨show (G p.1).trace ≤ C by linarith, show (G' p.2).trace ≤ C by linarith⟩
  · simpa only [block_factor_add, mul_mul_mul_comm (b _)] using mul_mem_finite_place_sum (a3 τ hτ).1 (def_100 τ hτ).1
  · simpa only [block_factor_add, map_mul, mul_mul_mul_comm (σ (b _))] using mul_mem_finite_place_sum (a3 τ hτ).2 (def_100 τ hτ).2
theorem conjugate_at_level_eval {κ : Type} {f f' : WittCoordinateLift g → κ → ℂ} (h : ∀ c, is_conjugate_at_level N σ (fun τ => f τ c) fun τ => f' τ c)
    (P : MvPolynomial κ ℂ) : is_conjugate_at_level N σ (fun τ => eval (f τ) P) fun τ => eval (f' τ) (map (σ : ℂ →+* ℂ) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using scalar_conjugate_at_level c
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p c hp => simpa only [map_mul, map_X, eval_X] using hp.mul (h c)
theorem is_conjugate_at_level.exists_bounded_local_ideal_expansion (hN : 0 < N) {F F' : WittCoordinateLift g → ℂ} (h : is_conjugate_at_level N σ F F') (h0 : ∀ τ ∈ exi_130 g, F τ = 0) {τ : WittCoordinateLift g}
    (hτ : τ ∈ exi_130 g) : F' τ = 0 := by
  obtain ⟨Ξ, G, b, a1, a2, a3⟩ := h
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 := has_sum_zero_frequency_fiber (a3 τ hτ).1.summable.norm (fun ξ (p : Fin g × Fin g) => G ξ p.1 p.2) fun t => by
    let S : WittCoordinateLift g := Matrix.of fun i j => (t (i, j) : ℂ)
    have hs : τ + (N : ℂ) ^ 2 • (S + Sᵀ) ∈ exi_130 g := by
      refine ⟨hτ.1.add ((isSymm_add_transpose_self S).smul _), ?_⟩
      convert hτ.2 using 1
      ext i j; simp [S, sq]
    rw [← h0 _ hs, ← (a3 _ hs).1.tsum_eq]
    congr 1; ext ξ
    rw [mul_assoc, block_sum_equiv, block_sum_equiv, ← determinant_product_equations_add]
    congr 2
    have e1 : (com_124 (G ξ) * S).trace = (com_124 (G ξ) * Sᵀ).trace := by
      rw [← trace_transpose, transpose_mul, ← complexify_transpose_1, (a1 ξ).2.eq, trace_mul_comm]
    have e2 : (com_124 (G ξ) * Sᵀ).trace = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (fun p : Fin g × Fin g => G ξ p.1 p.2) ⬝ᵥ siegel_lattice_integrality t := by
      simp [trace, mul_apply, dotProduct, int_family_apply, siegel_lattice_integrality, S, complexify_quadratic_matrix_apply, Fintype.sum_prod_type]
    rw [mul_add, mul_smul_comm, mul_add, trace_add, trace_smul, trace_add, e1, e2, smul_eq_mul]
    field_simp; ring
  have h2 := ((Equiv.sigmaFiberEquiv G).hasSum_iff.2 (a3 τ hτ).2).sigma (g := fun _ => 0) fun G₀ => by
    have : Fintype {ξ // G ξ = G₀} := ((a2 G₀.trace).subset fun ξ (h : G ξ = G₀) => h ▸ le_refl (G ξ).trace).fintype
    have h3 : HasSum (fun ξ : {ξ // G ξ = G₀} => b ξ * block_sum_equiv N τ G₀) 0 := by
      refine (hasSum_subtype_iff_indicator (s := {ξ | G ξ = G₀}) (f := fun ξ => b ξ * block_sum_equiv N τ G₀)).2 ?_
      refine has_sum_congr (h1 fun p => G₀ p.1 p.2) fun ξ => ?_
      by_cases h : G ξ = G₀
      · simp [h]
      · rw [Set.indicator_of_notMem (s := {ξ | G ξ = G₀}) h, if_neg fun h' => h (by ext i j; exact (congrFun h' (i, j)).symm)]
    have h4 := (hasSum_fintype _).unique h3
    rw [← Finset.sum_mul, mul_eq_zero_iff_right (show block_sum_equiv N τ G₀ ≠ 0 from ex_pow_succ_ne_zero _)] at h4
    have h5 := hasSum_fintype fun ξ : {ξ // G ξ = G₀} => σ (b ξ) * block_sum_equiv N τ G₀
    rw [← Finset.sum_mul, ← map_sum, h4, map_zero, zero_mul] at h5
    refine has_sum_congr h5 fun ξ => ?_
    simp [ξ.2]
  exact h2.unique hasSum_zero

def coefficient_bound_of_algebraic_independence (g : ℕ) (k : ℤ) : upper_half_plane_relation g ℤ := fromBlocks (k • 1) 0 0 1
theorem level_matrix_mul_vec_inl (k : ℤ) (y : power_series_order_ideal g → ℤ) : (coefficient_bound_of_algebraic_independence g k *ᵥ y) ∘ .inl = k • (y ∘ .inl) := by
  simp [coefficient_bound_of_algebraic_independence, fromBlocks_mulVec, smul_mulVec, -zsmul_eq_mul]
theorem level_matrix_mul_vec_inr (k : ℤ) (y : power_series_order_ideal g → ℤ) : (coefficient_bound_of_algebraic_independence g k *ᵥ y) ∘ .inr = y ∘ .inr := by simp [coefficient_bound_of_algebraic_independence, fromBlocks_mulVec]
theorem singleton_weight_matrix_equals_diagonal : coefficient_bound_of_algebraic_independence g 1 = 1 := by simp [coefficient_bound_of_algebraic_independence]
theorem exponential_phase_identity (hN : 0 < N) (τ : WittCoordinateLift g) (y : power_series_order_ideal g → ℤ) (k : ℤ) (n : Fin g → ℤ) :
    term τ ((N : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (coefficient_bound_of_algebraic_independence g k *ᵥ y)) n =
      ex ((2 * ((N : ℤ) • n - y ∘ .inr) ⬝ᵥ (y ∘ .inl) + (y ∘ .inr) ⬝ᵥ (y ∘ .inl) : ℤ) * (k / (2 * N ^ 2 : ℕ))) *
        block_sum_equiv N τ (vecMulVec ((N : ℤ) • n - y ∘ .inr) ((N : ℤ) • n - y ∘ .inr)) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have e1 : ((N : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (coefficient_bound_of_algebraic_independence g k *ᵥ y)) ∘ .inl = (N : ℂ)⁻¹ • (k : ℂ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (y ∘ .inl) := by
    rw [← complex_map_nsmul, ← level_matrix_mul_vec_inl]; rfl
  have e2 : ((N : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (coefficient_bound_of_algebraic_independence g k *ᵥ y)) ∘ .inr = (N : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (y ∘ .inr) := by rw [← level_matrix_mul_vec_inr k y]; rfl
  have spe_100 : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n - (N : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (y ∘ .inr) = (N : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero ((N : ℤ) • n - y ∘ .inr) := by
    rw [map_sub, complex_map_nsmul, smul_sub, Int.cast_natCast, inv_smul_smul₀ hN']
  rw [term, e1, e2, spe_100, block_sum_equiv, ← determinant_product_equations_add]
  generalize (N : ℤ) • n - y ∘ .inr = w
  have finite_prime_condition_of_max_valuation_diff : (com_124 (vecMulVec w w) * τ).trace = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero w ⬝ᵥ τ *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero w := by
    rw [trace_mul_comm]
    simp [trace, mul_apply, dotProduct, mulVec, int_family_apply, complexify_quadratic_matrix_apply, vecMulVec_apply, Finset.mul_sum, mul_comm,
      mul_left_comm]
  congr 1
  simp only [finite_prime_condition_of_max_valuation_diff, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, cast_dot_product]
  generalize w ⬝ᵥ (y ∘ .inl) = p
  generalize (y ∘ Sum.inr) ⬝ᵥ (y ∘ .inl) = q
  push_cast; field_simp; ring
theorem conjugate_at_level_complex_transform (hN : 0 < N) {k : ℤ} (hk : σ (ex (1 / (2 * N ^ 2 : ℕ))) = ex (k / (2 * N ^ 2 : ℕ))) (y : power_series_order_ideal g → ℤ) :
    is_conjugate_at_level N σ (fun τ => period_point_functional τ ((N : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero y)) fun τ => period_point_functional τ ((N : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (coefficient_bound_of_algebraic_independence g k *ᵥ y)) := by
  have ht : ∀ w : Fin g → ℤ, (vecMulVec w w).trace = ∑ i, w i * w i := fun w => rfl
  refine ⟨Fin g → ℤ, fun n => vecMulVec ((N : ℤ) • n - y ∘ .inr) ((N : ℤ) • n - y ∘ .inr), fun n =>
    ex ((2 * ((N : ℤ) • n - y ∘ .inr) ⬝ᵥ (y ∘ .inl) + (y ∘ .inr) ⬝ᵥ (y ∘ .inl) : ℤ) * (1 / (2 * N ^ 2 : ℕ))),
    fun n => ⟨Finset.sum_nonneg fun i _ => mul_self_nonneg _, transpose_vecMulVec _ _⟩, fun C => ?_, fun τ hτ => ⟨?_, ?_⟩⟩
  · refine ((Set.finite_Icc (fun _ : Fin g => -C) fun _ => C).preimage (f := fun n : Fin g → ℤ => (N : ℤ) • n - y ∘ .inr)
      fun a _ b _ h => smul_right_injective _ (Int.natCast_ne_zero.2 hN.ne') (sub_left_injective h)).subset fun n hn => ?_
    rw [Set.mem_setOf_eq, ht] at hn
    rw [Set.mem_preimage]
    generalize (N : ℤ) • n - y ∘ .inr = w at hn ⊢
    have := fun i => (Finset.single_le_sum (fun i _ => mul_self_nonneg (w i)) (Finset.mem_univ i)).trans hn
    exact ⟨fun i => by nlinarith [this i, Int.le_self_sq (-w i)], fun i => by nlinarith [this i, Int.le_self_sq (w i)]⟩
  · have := (summable_norm_theta_term hτ ((N : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero y)).of_norm.hasSum
    refine has_sum_congr this fun n => ?_
    have := exponential_phase_identity hN τ y 1 n
    rwa [singleton_weight_matrix_equals_diagonal, one_mulVec, Int.cast_one] at this
  · have := (summable_norm_theta_term hτ ((N : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (coefficient_bound_of_algebraic_independence g k *ᵥ y))).of_norm.hasSum
    refine has_sum_congr this fun n => ?_
    rw [exponential_phase_identity hN, map_ex_int_mul hk]

end SiegelGeometry.number_field_prime_condition_16
