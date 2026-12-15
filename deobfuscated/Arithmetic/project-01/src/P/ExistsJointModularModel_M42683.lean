import P.IsForm_M77845
import P.OfRealMatrixMul_M40100
import P.PeriodMatrixMulVecInt_M25111
import P.ExistsFinsetCoveringComplexRoots_M60084

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Module Height NumberField

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ} {g M H : ℕ}
  {P : Matrix (Fin g) κ ℂ}

omit [DecidableEq κ] in
theorem FlatGradedFrame.card_coordinate_extension (h : FlatGradedFrame P j) : Fintype.card κ = Fintype.card (Fin g ⊕ Fin g) := by
  let f : (κ → ℝ) →ₗ[ℝ] Fin g → ℂ := P.mulVecLin.restrictScalars ℝ ∘ₗ Complex.ofRealAm.toLinearMap.compLeft κ
  simpa [finrank_pi_fintype, mul_two] using (LinearEquiv.ofBijective f h.2).finrank_eq

theorem FlatGradedFrame.mem_integral_subring_of_intertwining (h : FlatGradedFrame P j) {U : Matrix κ κ ℤ} {A : Matrix (Fin g) (Fin g) ℂ}
    (k : P * U.map ((↑) : ℤ → ℂ) = A * P) : U ∈ integral_matrix_subring j := by
  have m (X Y : Matrix κ κ ℝ) : (X * Y).map ((↑) : ℝ → ℂ) = X.map ((↑) : ℝ → ℂ) * Y.map ((↑) : ℝ → ℂ) :=
    Matrix.map_mul (f := Complex.ofRealHom)
  have e : P * (j * U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) =
      P * (U.map ((↑) : ℤ → ℝ) * j).map ((↑) : ℝ → ℂ) := by
    rw [m, m, show (U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = U.map (↑) from rfl, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h.1, k, Matrix.smul_mul, k, Matrix.mul_assoc, h.1, Matrix.mul_smul]
  refine Subring.mem_centralizer_iff.2 ?_
  rintro _ rfl
  ext a b
  exact congrFun (h.2.1 (a₁ := fun a => _) (a₂ := fun a => _) (funext fun i => congrFun (congrFun e i) b)) a

omit [DecidableEq κ] in
theorem FlatGradedFrame.exists_joint_modular_model {Ω : Matrix (Fin g) (Fin g) ℂ} {j} (h : FlatGradedFrame (period_matrix_1 Ω) j) :
    FlatGradedFrame (fourfold_period_matrix_1 Ω) (blockDiagonal fun _ : Fin 4 => j) := by
  refine ⟨?_, ?_⟩
  · rw [blockDiagonal_map _ _ Complex.ofReal_zero]
    change ((blockDiagonal fun _ : Fin 4 => period_matrix_1 Ω) * blockDiagonal fun _ : Fin 4 =>
      j.map ((↑) : ℝ → ℂ)).submatrix finProdFinEquiv.symm id =
        (Complex.I • blockDiagonal fun _ : Fin 4 => period_matrix_1 Ω).submatrix finProdFinEquiv.symm id
    rw [← blockDiagonal_mul, h.1, ← blockDiagonal_smul]
    rfl
  have e (x : (Fin g ⊕ Fin g) × Fin 4 → ℝ) (i k) : (fourfold_period_matrix_1 Ω *ᵥ fun i => (x i : ℂ)) (finProdFinEquiv (i, k)) =
      (period_matrix_1 Ω *ᵥ fun a => (x (a, k) : ℂ)) i := by
    simp [fourfold_period_matrix_1, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, -Fintype.sum_sum_type]
  refine ⟨fun x y q => funext fun ⟨a, k⟩ => congrFun (h.2.1 (a₁ := fun a => x (a, k)) (a₂ := fun a => y (a, k))
    (funext fun i => (e x i k).symm.trans ((congrFun q _).trans (e y i k)))) a, fun z => ?_⟩
  choose x hx using fun k => h.2.2 fun i => z (finProdFinEquiv (i, k))
  refine ⟨fun a => x a.2 a.1, funext fun i => ?_⟩
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective i
  exact (e _ i k).trans (congrFun (hx k) i)

theorem IsInvariantCoveringOn.exists_polarization_form (h : FlatGradedFrame P j) (p : IsInvariantCoveringOn j E) :
    ∃ (W N : Matrix (Fin g) (Fin g) ℂ) (C : Matrix (Fin g ⊕ Fin g) κ ℤ) (D : Matrix κ (Fin g ⊕ Fin g) ℤ),
      IsForm_1 P W ∧ N.det ≠ 0 ∧ N * (period_matrix_1 W * C.map ((↑) : ℤ → ℂ)) = P ∧ Cᵀ * -J (Fin g) ℤ * C = E ∧
        C * D = 1 := by
  obtain ⟨W, N, C, s, d, e, f⟩ := exists_nonsingular_period_approximation h p.alternating p.positive
  have inv : C * (E⁻¹ * (Cᵀ * -J (Fin g) ℤ)) = 1 := (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq h.card_coordinate_extension)).1 (by
    rw [Matrix.mul_assoc, f, nonsing_inv_mul _ p.matrix_sum_identity])
  have cast (m : κ → ℤ) : (P *ᵥ fun i => (m i : ℂ)) = N *ᵥ period_matrix_1 W *ᵥ fun i => ((C *ᵥ m) i : ℂ) := by
    rw [← e, ← mulVec_mulVec, ← mulVec_mulVec]
    congr 2
    ext i
    simp [mulVec, dotProduct]
  refine ⟨W, N, C, _, ⟨s, N, d, fun z => ⟨?_, ?_⟩⟩, d, e, f, inv⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_ *ᵥ a, by rw [cast, mulVec_mulVec a, inv, one_mulVec]; rfl⟩
  · rintro ⟨m, q⟩
    exact ⟨C *ᵥ m, (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit) (q.trans (cast m))).symm⟩

def number_field_matrix_bound (g M H : ℕ) : ℕ := ((integer_tuple_list ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum ^
  (M ^ g * M ^ g * (M ^ g * M ^ g))

theorem exists_finite_order_relation_expansion (M₀ : M ≠ 0) (h_loc_9582 : 8 ∣ M) {n : ℕ} (hn : number_field_matrix_bound g M H ≤ n) (L : Fin (n + 1) → Type)
    [∀ i, Field (L i)] [∀ i, NumberField (L i)] (z : ∀ i, AlgebraicPeriodData g M (L i)) (hd : ∀ i, finrank ℚ (L i) ≤ H)
    (hy : ∀ i, mulHeight (z i).y ≤ H) : ∃ a b, a ≠ b ∧ ∃ c : ℂ, theta_coefficient M (z b).Ω = c • theta_coefficient M (z a).Ω := by
  classical
  obtain ⟨Z, c, m⟩ := exists_finset_covering_complex_roots (integer_tuple_list ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1))
  obtain ⟨a, -, b, -, ne, q⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.univ)
    (t := Fintype.piFinset fun _ => Z)
    (f := fun i (b : FiniteRelationWitnesses (Fin g) M × FiniteRelationWitnesses (Fin g) M) => theta_coefficient M (z i).Ω b.1 / theta_coefficient M (z i).Ω b.2)
    (by simpa [Nat.lt_succ_iff] using (Nat.pow_le_pow_left c _).trans hn) fun i _ => by
      refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun b => ?_)
      obtain ⟨κ, infinite_place_bounds_1, e⟩ := (z i).torsion_subgroup_reduction
      obtain ⟨l, a, o, r⟩ := exists_bounded_integer_relation_1 (z i).i (hd i) ((mul_height_div_le (z i).y b.1 b.2).trans (hy i))
      refine m _ l a o ?_
      simpa only [e, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ infinite_place_bounds_1, Function.comp_apply] using r
  obtain ⟨r, hr⟩ := Function.ne_iff.1 (normalized_point_ne_zero (z b).exi_130 (even_iff_two_dvd.2 (.trans (by decide) h_loc_9582)) M₀ 0)
  replace hr : theta_coefficient M (z b).Ω r ≠ 0 := fun q => hr (by
    rw [generic_point_eq_orbit_eval (z b).exi_130, trdeg_of_independent_coordinate_polynomials, zero_add, show EvenAutomorphicFunctionConditions _ _ = 0 from q, mul_zero, Pi.zero_apply])
  refine ⟨a, b, ne, theta_coefficient M (z b).Ω r / theta_coefficient M (z a).Ω r, funext fun s => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show _ / _ = _ / _ from congrFun q (s, r), div_mul_cancel₀ _ hr]

theorem FlatGradedFrame.exists_bounded_degree_period_data (h : FlatGradedFrame P j) (M₀ : M ≠ 0) (h_loc_9582 : 8 ∣ M) (level : differential_dimension_bound g ∣ M) {n : ℕ}
    (hn : number_field_matrix_bound g M H ≤ n) (k : ∀ W, IsForm_1 P W → ∃ (L : Eff_100.Equ_100) (_ : NumberField L) (z : AlgebraicPeriodData g M L),
      z.Ω = W ∧ finrank ℚ L ≤ H ∧ mulHeight z.y ≤ H) : real_matrix_bound_condition j n := fun F p => by
  choose W N C D form det eve_101 cont_diff_and_polynomial_of_linear_generators inv using fun i => (p i).exists_polarization_form h
  choose L _ z e hd hy using fun i => k _ (form i)
  obtain ⟨a, b, ne, c, q⟩ := exists_finite_order_relation_expansion M₀ h_loc_9582 hn (fun i => L i) z hd hy
  obtain ⟨T, U, t, u⟩ := exists_matrix_of_proportional_theta (z b) M₀ level (z a).exi_130 q
  rw [e, e] at t
  have m {α β γ : Type} [Fintype β] (X : Matrix α β ℤ) (Y : Matrix β γ ℤ) :
      (X * Y).map ((↑) : ℤ → ℂ) = X.map ((↑) : ℤ → ℂ) * Y.map ((↑) : ℤ → ℂ) :=
    Matrix.map_mul (f := Int.castRingHom ℂ)
  obtain ⟨X, cancel⟩ : ∃ X : Matrix κ κ ℤ, C a * X = U * C b :=
    ⟨D a * (U * C b), by rw [← Matrix.mul_assoc, inv, Matrix.one_mul]⟩
  refine ⟨a, b, ne, X, h.mem_integral_subring_of_intertwining (A := N a * T * (N b)⁻¹) ?_, ?_⟩
  · conv_lhs => rw [← eve_101 a, Matrix.mul_assoc, Matrix.mul_assoc, ← m, cancel, m, ← Matrix.mul_assoc _ (U.map _), ← t]
    conv_rhs => rw [← eve_101 b, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (det b).isUnit]
    simp only [Matrix.mul_assoc]
  · rw [← cont_diff_and_polynomial_of_linear_generators a, ← cont_diff_and_polynomial_of_linear_generators b, Matrix.mul_assoc, Matrix.mul_assoc, cancel, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← transpose_mul, cancel, transpose_mul]
    conv_rhs => rw [← u]
    simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]

theorem computable_matrix_of_level_bound {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (p : arithmetic_matrix_condition_14) (hM : Computable M) (hC : Computable₂ C)
    (h : polynomial_growth_bounds_compatible M C) (level : ∀ g, differential_dimension_bound g ∣ M g) : computable_block_diagonal_frame_bound := by
  obtain ⟨D, hD, p⟩ := p
  obtain ⟨E, hE, e⟩ : ∃ E : ℕ × ℕ → ℕ, Computable E ∧ ∀ n g, E (n, g) = D (n + M g) :=
    ⟨_, (by fun_prop : Computable fun x : ℕ × ℕ => D (x.1 + M x.2)), fun _ _ => rfl⟩
  obtain ⟨B, hB, b⟩ : ∃ B : ℕ × ℕ → ℕ, Computable B ∧ ∀ x, ∀ i ≤ E x, C x.2 i ≤ B x :=
    ⟨fun x => ((List.range (E x + 1)).map (C x.2)).sum, int_106.val_166.computable_list_sum_3 (int_106.val_166.map (by fun_prop)
      (hC.comp (Computable.snd.comp .fst) .snd)), fun x _ => le_sum_range_of_le _⟩
  obtain ⟨W, hW, w⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((integer_tuple_list ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, int_106.val_166.computable_list_sum_3 (int_106.val_166.map computable_integer_tuple_list (int_106.val_166.tuple_height .snd)), fun _ => rfl⟩
  obtain ⟨R, hR, r⟩ : ∃ R : ℕ × ℕ → ℕ, Computable R ∧
      ∀ x, R x = number_field_matrix_bound x.2 (M x.2) (3 ^ ((B x + 1) * (1 + E x))) :=
    ⟨_, (by fun_prop : Computable fun x : ℕ × ℕ => W (3 ^ ((B x + 1) * (1 + E x))) ^
      (M x.2 ^ x.2 * M x.2 ^ x.2 * (M x.2 ^ x.2 * M x.2 ^ x.2))), fun _ => by rw [w, number_field_matrix_bound]⟩
  refine ⟨fun n => ((List.range (8 * n * 4 + 1)).map fun g => R (n, g)).sum, by fun_prop,
    fun n K _ A σ U t u hK hA good x => ?_⟩
  obtain ⟨M₀, h_loc_9582, θ⟩ := h (8 * Eff_100.dim A * 4)
  obtain ⟨Ω, f, k⟩ := p n _ M₀ h_loc_9582 K A σ U t u hK hA good x
  refine ⟨Ω, f, fun j q => q.exists_joint_modular_model.exists_bounded_degree_period_data M₀ h_loc_9582 (level _) ((r (n, _)).ge.trans
    (le_sum_range_of_le (fun g => R (n, g)) (by gcongr))) fun V s => ?_⟩
  obtain ⟨L, _, z, rfl, deg, scaled_ball_mean_le_integral⟩ := k V s
  rw [← e] at deg scaled_ball_mean_le_integral
  have : 0 ≤ Real.log |(discr L : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  refine ⟨L, ‹_›, z, rfl, (deg.trans (by nlinarith)).trans (Nat.lt_pow_self (by decide)).le,
    mul_height_le_of_log_height_le_1 ((θ L z).trans ?_)⟩
  push_cast
  gcongr
  exact_mod_cast (b _ _ deg).trans (Nat.le_succ _)

end NumberFieldEmbeddings_1
