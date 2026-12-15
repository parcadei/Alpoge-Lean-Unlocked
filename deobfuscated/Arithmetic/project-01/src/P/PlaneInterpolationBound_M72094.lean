import P.LatticeMatrixCondition_M54520
import P.ThetaMatrixRelationRefl_M14342
import P.PeriodMatrixMulVecInt_M25111
import P.ExistsAuxiliaryOfOrbitApproximation_M55780

namespace NumberFieldEmbeddings_1

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {g M k : ℕ}

theorem exists_bounded_cover_list {X T : Type} [Nonempty X] (S : Finset T) {R : X → X → Prop} {code : X → T → Prop}
    (h : ∀ x y t, code x t → code y t → R x y) :
    ∃ S' : Finset X, S'.card ≤ S.card ∧ ∀ x, ∀ t ∈ S, code x t → ∃ y ∈ S', R x y := by
  classical
  exact ⟨S.image fun t => Classical.epsilon (code · t), Finset.card_image_le, fun x t ht hx =>
    ⟨_, Finset.mem_image_of_mem _ ht, h x _ t hx (Classical.epsilon_spec (p := (code · t)) ⟨x, hx⟩)⟩⟩

open ComplexArithmetic.K Module Height in
theorem uniform_algebraic_period_height_bound (M₀ : M ≠ 0) (h_loc_9582 : 8 ∣ M) (level : differential_dimension_bound g ∣ M) (H : ℕ) :
    ∃ S : Finset (Matrix (Fin g) (Fin g) ℂ), S.card ≤ number_field_matrix_bound g M H ∧ ∀ (L : Type) [Field L] [NumberField L]
      (z : AlgebraicPeriodData g M L), finrank ℚ L ≤ H → mulHeight z.y ≤ H → ∃ Ω ∈ S, ∃ (T : Matrix (Fin g) (Fin g) ℂ)
        (U : Matrix _ _ ℤ), T * period_matrix_1 z.Ω = period_matrix_1 Ω * U.map ((↑) : ℤ → ℂ) ∧
          Uᵀ * J (Fin g) ℤ * U = J (Fin g) ℤ := by
  classical
  obtain ⟨Z, c, m⟩ := exists_finset_covering_complex_roots (integer_tuple_list ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1))
  obtain ⟨S, hS, rep⟩ := exists_bounded_cover_list (Fintype.piFinset fun _ : FiniteRelationWitnesses (Fin g) M × FiniteRelationWitnesses (Fin g) M => Z)
    (R := fun Ω Ω' : Matrix (Fin g) (Fin g) ℂ => Adj_101 Ω' ∧ ∃ c : ℂ, theta_coefficient M Ω = c • theta_coefficient M Ω')
    (code := fun Ω t => Adj_101 Ω ∧ t = fun b => theta_coefficient M Ω b.1 / theta_coefficient M Ω b.2) fun Ω Ω' t ⟨s, e⟩ ⟨s', e'⟩ => by
      obtain ⟨b, hb⟩ := Function.ne_iff.1 (normalized_point_ne_zero s (even_iff_two_dvd.2 (.trans (by decide) h_loc_9582)) M₀ 0)
      replace hb : theta_coefficient M Ω b ≠ 0 := fun q => hb (by
        rw [generic_point_eq_orbit_eval s, trdeg_of_independent_coordinate_polynomials, zero_add, show EvenAutomorphicFunctionConditions _ _ = 0 from q, mul_zero, Pi.zero_apply])
      refine ⟨s', theta_coefficient M Ω b / theta_coefficient M Ω' b, funext fun a => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show _ / _ = _ / _ from congrFun (e'.symm.trans e) (a, b),
        div_mul_cancel₀ _ hb]
  refine ⟨S, hS.trans (by simpa [number_field_matrix_bound] using Nat.pow_le_pow_left c _), fun L _ _ z hd hy => ?_⟩
  obtain ⟨Ω, mem, s, c, q⟩ := rep z.Ω _ (Fintype.mem_piFinset.2 fun b => by
    obtain ⟨κ, infinite_place_bounds_1, e⟩ := z.torsion_subgroup_reduction
    obtain ⟨l, a, o, r⟩ := exists_bounded_integer_relation_1 z.i hd ((mul_height_div_le z.y b.1 b.2).trans hy)
    refine m _ l a o ?_
    simpa only [e, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ infinite_place_bounds_1, Function.comp_apply] using r)
    ⟨z.exi_130, rfl⟩
  exact ⟨Ω, mem, exists_matrix_of_proportional_theta z M₀ level s q⟩

omit [DecidableEq κ] in
theorem FlatGradedFrame.matrix_correspondence_of_period_eq {P P' : Matrix (Fin g) κ ℂ} {j j' : Matrix κ κ ℝ} (h : FlatGradedFrame P j) (h' : FlatGradedFrame P' j')
    {U : Matrix κ κ ℤ} {A : Matrix (Fin g) (Fin g) ℂ} (k : P' * U.map ((↑) : ℤ → ℂ) = A * P) : matrix_correspondence j j' U := by
  have m (X Y : Matrix κ κ ℝ) : (X * Y).map ((↑) : ℝ → ℂ) = X.map ((↑) : ℝ → ℂ) * Y.map ((↑) : ℝ → ℂ) :=
    Matrix.map_mul (f := Complex.ofRealHom)
  have e : P' * (U.map ((↑) : ℤ → ℝ) * j).map ((↑) : ℝ → ℂ) =
      P' * (j' * U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) := by
    rw [m, m, show (U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = U.map (↑) from rfl, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h'.1, k, Matrix.smul_mul, k, Matrix.mul_assoc, h.1, Matrix.mul_smul]
  ext a b
  exact congrFun (h'.2.1 (a₁ := fun a => _) (a₂ := fun a => _) (funext fun i => congrFun (congrFun e i) b)) a

theorem matrix_mul_scalar_comm {C D : Matrix κ κ ℤ} (k₀ : k ≠ 0) (h : D * C = k • 1) : C * D = k • 1 := by
  have d : C.det ≠ 0 := fun e => by
    have := congrArg det h
    rw [det_mul, e, mul_zero, ← natCast_zsmul, det_smul, det_one, mul_one] at this
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 k₀) this.symm
  have e : C * D * C * C.adjugate = k • 1 * C * C.adjugate := by
    rw [Matrix.mul_assoc C, h, Matrix.mul_smul, Matrix.smul_mul k 1, Matrix.mul_one, Matrix.one_mul]
  rw [Matrix.mul_assoc, Matrix.mul_assoc _ C, mul_adjugate, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.mul_one] at e
  exact smul_right_injective _ d e

def modular_matrix_solution_set (k : ℕ) (C : Matrix κ κ ℤ) : Set (κ → ZMod k) := Set.range fun (m : κ → ℤ) i => (C *ᵥ m) i

theorem exists_matrix_factor_of_equal_reduction {C C' D : Matrix κ κ ℤ} (h : C' * D = k • 1)
    (e : modular_matrix_solution_set k C = modular_matrix_solution_set k C') : ∃ a, C = C' * a := by
  have (l : κ) : ∃ m, C *ᵥ Pi.single l 1 = C' *ᵥ m := by
    obtain ⟨m, hm⟩ := e.le ⟨Pi.single l 1, rfl⟩
    choose q hq using fun j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun hm j)
    refine ⟨m + D *ᵥ q, funext fun j => ?_⟩
    rw [mulVec_add, mulVec_mulVec, h, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, ← hq,
      add_sub_cancel]
  choose m hm using this
  refine ⟨of fun i l => m l i, ext fun i l => ?_⟩
  simpa [mul_apply, mulVec, dotProduct, Pi.single_apply] using congrFun (hm l) i

def period_residue_condition (k : ℕ) (x : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℝ × Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ)
    (t : Matrix (Fin g) (Fin g) ℂ × Set (polynomial_map_family_condition g → ZMod k)) : Prop :=
  ∃ (N : Matrix (Fin g) (Fin g) ℂ) (C D : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ), IsUnit N.det ∧
    FlatGradedFrame (N * (period_matrix_1 t.1 * C.map ((↑) : ℤ → ℂ))) x.1 ∧ Cᵀ * -J (Fin g) ℤ * C = x.2 ∧ D * C = k • 1 ∧
      modular_matrix_solution_set k C = t.2

theorem period_residue_condition.plane_interpolation_bound (k₀ : k ≠ 0) {x y : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℝ × Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ} {t}
    (hx : period_residue_condition k x t) (hy : period_residue_condition k y t) : ∃ a, IsUnit a ∧ matrix_correspondence x.1 y.1 a ∧ aᵀ * y.2 * a = x.2 := by
  obtain ⟨N, C, D, u, p, f, d, r⟩ := hx
  obtain ⟨N', C', D', -, p', f', d', r'⟩ := hy
  obtain ⟨a, ha⟩ := exists_matrix_factor_of_equal_reduction (matrix_mul_scalar_comm k₀ d') (r.trans r'.symm)
  obtain ⟨b, hb⟩ := exists_matrix_factor_of_equal_reduction (matrix_mul_scalar_comm k₀ d) (r'.trans r.symm)
  have norm_bound_operator_action : a * b = 1 := by
    have : D' * C' = D' * C' * (a * b) := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc C', ← ha, ← hb]
    rw [d', Matrix.smul_mul, Matrix.one_mul, ← natCast_zsmul, ← natCast_zsmul] at this
    exact (smul_right_injective _ (Nat.cast_ne_zero.2 k₀) this).symm
  refine ⟨a, .of_mul_eq_one b norm_bound_operator_action, p.matrix_correspondence_of_period_eq p' (A := N' * N⁻¹) ?_, ?_⟩
  · rw [Matrix.mul_assoc N' N⁻¹, nonsing_inv_mul_cancel_left _ _ u, ha, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 2
    exact (Matrix.map_mul (f := Int.castRingHom ℂ)).symm
  · rw [← f, ← f', ha, transpose_mul]
    simp only [Matrix.mul_assoc]

theorem period_matrix_compatibility_2 {Ω Ω' N T : Matrix (Fin g) (Fin g) ℂ} {C D U E : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ} {j}
    (d : N.det ≠ 0) (p : FlatGradedFrame (N * (period_matrix_1 Ω * C.map ((↑) : ℤ → ℂ))) j) (f : Cᵀ * -J (Fin g) ℤ * C = E)
    (i : D * C = k • 1) (t : T * period_matrix_1 Ω = period_matrix_1 Ω' * U.map ((↑) : ℤ → ℂ))
    (u : Uᵀ * J (Fin g) ℤ * U = J (Fin g) ℤ) : period_residue_condition k (j, E) (Ω', modular_matrix_solution_set k (U * C)) := by
  have m (X Y : Matrix (polynomial_map_family_condition g) (polynomial_map_family_condition g) ℤ) :
      (X * Y).map ((↑) : ℤ → ℂ) = X.map ((↑) : ℤ → ℂ) * Y.map ((↑) : ℤ → ℂ) :=
    Matrix.map_mul (f := Int.castRingHom ℂ)
  obtain ⟨V, hV⟩ : ∃ V, V * U = 1 := ⟨-J (Fin g) ℤ * (Uᵀ * J (Fin g) ℤ), by
    rw [Matrix.mul_assoc, u, Matrix.neg_mul, J_squared, neg_neg]⟩
  have hT : IsUnit T.det := by
    refine isUnit_det_of_right_inverse (B := period_matrix_1 Ω * V.map ((↑) : ℤ → ℂ) *
      (fromRows 0 1 : Matrix (polynomial_map_family_condition g) (Fin g) ℂ)) ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, t, Matrix.mul_assoc (period_matrix_1 Ω'), ← m, mul_eq_one_comm.1 hV]
    simp [fromCols_mul_fromRows]
  refine ⟨N * T⁻¹, U * C, D * V, ?_, ?_, ?_, ?_, rfl⟩
  · rw [det_mul]
    exact d.isUnit.mul (isUnit_nonsing_inv_det T hT)
  · rwa [m, ← Matrix.mul_assoc _ (U.map _), ← t, Matrix.mul_assoc N, Matrix.mul_assoc T,
      nonsing_inv_mul_cancel_left _ _ hT]
  · rw [← f, transpose_mul]
    conv_rhs => rw [← u]
    simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, hV, Matrix.one_mul, i]

open NumberField Module IdealMatrices int_106 finite_place_sum finite_place_sum.ControlledFiberMap PlaneCurveParametrizationData in
theorem lattice_matrix_condition.exists_common_field_of_definition {K : Eff_100.Equ_100} [NumberField K] {A : Eff_100.Abe_100 K} {σ : K →+* ℂ} {U}
    {t : Fin (Eff_100.dim A) → _} {u : _ →+ Eff_100.WittCoordinateLift A σ} {b n : ℕ} {Ω} (h : lattice_matrix_condition u.ker Ω k) (k₀ : k ≠ 0)
    (M₀ : M ≠ 0) (h_loc_9582 : 8 ∣ M) (hb : finrank ℚ K ≤ b) (hA : Eff_100.dim A ≤ b)
    (good : ∀ (w : Eff_100.Pad_200 K) (E : Eff_100.TaggedMatrixPreservation w), n < E.p → Eff_100.iterated_derivative_bound A w)
    (x : Eff_100.AbelianUniformizationCondition (U := U) t u) : ∃ (L : Eff_100.Equ_100) (_ : NumberField L) (z : AlgebraicPeriodData _ M L),
      z.Ω = Ω ∧ finrank ℚ L ≤ number_field_degree_bound_5 (b + M + k) := by
  obtain ⟨h_mem_2487, N, hN, ker, exp⟩ := h
  obtain ⟨P, out, -⟩ := approximate_translation_weight_bound K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ := abelian_uniformization_of_dimension (A := commuting_span_involution_bound A) (g := Eff_100.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ h_mem_2487 hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ := frobenius_lift_bound (n := b + M + k) (hb.trans (by omega))
    (by omega) M₀ (by omega) h_loc_9582 (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (B.bounded_doubled_coordinates k₀ r)
    (by omega) k₀ le_add_self fun _ => B.affine_lie_morphism_of_torsion_fixed k₀ r
  exact ⟨L, ‹_›, z, eq, le_add_right deg⟩

theorem exists_computable_degree_majorant {α : Type} [Primcodable α] {b m f h g : α → ℕ} (hb : Computable b) (hm : Computable m)
    (hf : Computable f) (hh : Computable h) (hg : Computable g) : ∃ Y : α → ℕ, Computable Y ∧
      ∀ x, number_field_degree_bound_5 (b x + m x + f x) + h x + (g x + g x + 1 + m x) = Y x :=
  have := computable_number_field_degree_bound
  ⟨fun x => number_field_degree_bound_5 (b x + m x + f x) + h x + (g x + g x + 1 + m x), by fun_prop, fun _ => rfl⟩

theorem computable_differential_dimension_bound : Computable differential_dimension_bound := by
  have h : Computable fun g => genus_level_degree_bound g 2 := computable_genus_degree_bound.comp .id (.const 2)
  unfold differential_dimension_bound
  exact ind_102.val_166.mul (.const 2) (ind_102.val_166.counting_profile_condition_factorial (ind_102.val_166.mul (by fun_prop) h))

theorem exists_computable_matrix_bound {α : Type} [Primcodable α] {m f h g : α → ℕ} (hm : Computable m) (hf : Computable f)
    (hh : Computable h) (hg : Computable g) : ∃ R : α → ℕ, Computable R ∧
      ∀ x, R x = number_field_matrix_bound (g x) (m x) (3 ^ h x) * 2 ^ f x ^ (g x + g x) := by
  refine ⟨_, ?_, fun _ => rfl⟩
  obtain ⟨W, hW, e⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H,
      ((integer_tuple_list ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum = W H :=
    ⟨_, int_106.val_166.computable_list_sum_3 (int_106.val_166.map computable_integer_tuple_list (int_106.val_166.tuple_height .snd)), fun _ => rfl⟩
  simp only [number_field_matrix_bound, e]
  fun_prop

theorem matrix_finset_bound_of_computable {β : ℕ → ℕ} (hβ : Computable β) (l : arithmetic_matrix_condition_15 β) : number_field_matrix_condition_1 β := by
  classical
  obtain ⟨H, hH, low⟩ := l
  obtain ⟨Q, hQ, q⟩ := log_height_le_of_orbit_approximation
  obtain ⟨M, hM, M₀, h_loc_9582, level⟩ : ∃ M : ℕ → ℕ, Computable M ∧ (∀ g, M g ≠ 0) ∧ (∀ g, 8 ∣ M g) ∧
      ∀ g, differential_dimension_bound g ∣ M g :=
    ⟨fun g => 8 * differential_dimension_bound g, ind_102.val_166.mul (.const 8) computable_differential_dimension_bound,
      fun g => by unfold differential_dimension_bound; positivity, fun _ => dvd_mul_right _ _, fun _ => dvd_mul_left _ _⟩
  obtain ⟨G, hG, bound⟩ : ∃ G : ℕ × ℕ → ℕ, Computable G ∧ ∀ n k, H n k = G (n, k) := ⟨_, hH, fun _ _ => rfl⟩
  simp only [bound] at low
  obtain ⟨Y, hY, y⟩ := exists_computable_degree_majorant (α := (ℕ × ℕ) × ℕ) (b := fun x => β x.1.1) (m := fun x => M x.2)
    (f := fun x => x.1.2.factorial) (h := fun x => G x.1) (g := fun x => x.2) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) .snd
  obtain ⟨R, hR, r⟩ := exists_computable_matrix_bound (α := (ℕ × ℕ) × ℕ) (m := fun x => M x.2) (f := fun x => x.1.2.factorial)
    (h := fun x => Q (Y x) + Y x) (g := fun x => x.2) (by fun_prop) (by fun_prop) (by fun_prop) .snd
  obtain ⟨B, hB, sum⟩ : ∃ B : ℕ × ℕ → ℕ, Computable B ∧ ∀ x, ∀ g ≤ β x.1, R (x, g) ≤ B x :=
    ⟨fun x => ((List.range (β x.1 + 1)).map fun g => R (x, g)).sum, by fun_prop,
      fun x g => le_sum_range_of_le fun g => R (x, g)⟩
  refine ⟨fun n k => B (n, k), hB, fun n k => ?_⟩
  replace y := fun g => y ((n, k), g)
  dsimp only at y
  have k₀ := k.factorial_ne_zero
  have := NeZero.mk k₀
  choose S c m using fun g =>
    uniform_algebraic_period_height_bound (M₀ g) (h_loc_9582 g) (level g) (3 ^ (Q (Y ((n, k), g)) + Y ((n, k), g)))
  choose S' c' m' using fun g => exists_bounded_cover_list (S g ×ˢ Finset.univ)
    fun x y t => period_residue_condition.plane_interpolation_bound (g := g) (x := x) (y := y) (t := t) k₀
  refine ⟨fun g => if g ≤ β n then S' g else ∅, fun g => ?_, fun K _ A σ g F hb hg hK good E hE => ?_⟩
  · beta_reduce
    split_ifs with hg
    · refine (c' g).trans (le_trans ?_ (sum (n, k) g hg))
      rw [Finset.card_product, r]
      exact Nat.mul_le_mul (c g) (by simp)
    · exact Nat.zero_le _
  obtain rfl := F.dim_eq
  obtain ⟨Ω, N, X, s, d, eve_101, f⟩ := exists_nonsingular_period_approximation F.flat_graded_frame hE.alternating hE.positive
  obtain ⟨E', hle_121⟩ := hE.exponent
  have i : E' * (Xᵀ * -J _ ℤ) * X = k.factorial • 1 := by rw [Matrix.mul_assoc, f, hle_121]
  have cast (m : polynomial_map_family_condition _ → ℤ) :
      (F.period *ᵥ fun i => (m i : ℂ)) = N *ᵥ period_matrix_1 Ω *ᵥ fun i => ((X *ᵥ m) i : ℂ) := by
    rw [← eve_101, ← mulVec_mulVec, ← mulVec_mulVec]
    congr 2
    ext i
    simp [mulVec, dotProduct]
  have cover : lattice_matrix_condition F.exp.ker Ω k.factorial := by
    refine ⟨s, N, d, fun v q => ((F.kernel _).1 q).elim fun m q => ⟨X *ᵥ m, Eq.symm
      (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit) (q.trans (cast m)))⟩, ?_⟩
    rintro _ ⟨v, rfl⟩
    refine (F.kernel _).2 ⟨(E' * (Xᵀ * -J _ ℤ)) *ᵥ v, ?_⟩
    rw [cast, mulVec_mulVec v, matrix_mul_scalar_comm k₀ i, smul_mulVec, one_mulVec, ← mulVec_smul]
    exact congrArg _ (map_nsmul ((period_matrix_1 Ω).mulVecLin.toAddMonoidHom.comp
      ((Int.castAddHom ℂ).compLeft _)) _ v).symm
  have small := low n k K A _ _ _ _ hb hg hK good F.exp_parameter_spec Ω cover
  obtain ⟨L, _, z, rfl, deg⟩ := cover.exists_common_field_of_definition k₀ (M₀ (Eff_100.dim A)) (h_loc_9582 _) hb hg good F.exp_parameter_spec
  replace deg := y _ ▸ le_add_right (le_add_right deg)
  obtain ⟨Ω, mem, T, U, t, u⟩ := m _ L z ((le_add_left deg).trans (Nat.lt_pow_self (by decide)).le)
    (mul_height_le_of_log_height_le_1 ((q _ _ 1 _ _ L z _ (y _ ▸ le_add_left le_rfl) one_ne_zero (M₀ _) deg z.exi_130
      (small.mono (y _ ▸ le_add_right le_add_self)) (theta_matrix_relation_refl _)).trans (Nat.cast_le.2 le_self_add)))
  simp only [hg, ite_true]
  exact m' _ (F.complex, E) _ (Finset.mem_product.2 ⟨mem, Finset.mem_univ _⟩)
    (period_matrix_compatibility_2 d (eve_101 ▸ F.flat_graded_frame) f i t u)

end NumberFieldEmbeddings_1
