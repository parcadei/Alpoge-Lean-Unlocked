import P.IsIntegralOfPrimeLocalTests_M36407
set_option autoImplicit false

namespace ValuedFieldExtensions_3.ValuationPullbackBounds
open MvPolynomial Filter ValuedFieldExtensions_6 E291425 Matrix Topology
open scoped ENNReal
noncomputable section

theorem exists_integer_basis_of_coeff_bound {Q ι : Type} [Field Q] [Finite ι] (I : Ideal (MvPolynomial ι Q)) (e : ℕ) : ∃ (N : ℕ) (m : Fin N → MvPolynomial ι Q),
    (∀ l, (m l).IsHomogeneous e) ∧ (∀ a : Fin N → Q, ∑ l, C (a l) * m l ∈ I → a = 0) ∧
      ∀ G : MvPolynomial ι Q, G.IsHomogeneous e → ∃ a : Fin N → Q, ∑ l, C (a l) * m l - G ∈ I := by
  have : FiniteDimensional Q (homogeneousSubmodule ι Q e) := Submodule.finiteDimensional_of_le (S₂ := restrictTotalDegree ι Q e)
    fun G h => (mem_restrictTotalDegree _ _ _).2 (IsHomogeneous.totalDegree_le h)
  let B := Module.finBasis Q ((homogeneousSubmodule ι Q e).map (Ideal.Quotient.mkₐ Q I).toLinearMap)
  choose m h1 h2 using fun l => (B l).2
  have k : ∀ a : Fin _ → Q, (∑ l, a l • B l).1 = Ideal.Quotient.mkₐ Q I (∑ l, C (a l) * m l) := fun a => by
    simp only [Submodule.coe_sum, Submodule.coe_smul, ← h2, C_mul', map_sum, map_smul, AlgHom.toLinearMap_apply]
  exact ⟨_, m, h1, fun a q => _root_.funext (Fintype.linearIndependent_iff.1 B.linearIndependent a (Subtype.ext
    ((k a).trans (Ideal.Quotient.eq_zero_iff_mem.2 q)))), fun G h => ⟨_, Ideal.Quotient.eq.1 ((k _).symm.trans
      (congrArg Subtype.val (B.sum_repr ⟨_, G, h, rfl⟩)))⟩⟩
variable {σ : RationalUltrascale} {D : PairedRepresentationBounds σ} (A : SplitLieQuotient D.J) (a : Fin 2)
abbrev WittCoordinateLift (D : PairedRepresentationBounds σ) := Fin (D.M + 1) → σ.Q
def ψ (z : WittCoordinateLift D) (k : Fin (A.r a)) : σ.Q := aeval z (A.P a k)
def exists_fraction_of_adjoin_eq (y : ℕ → WittCoordinateLift D) : Matrix (Fin (A.r a)) (Fin (A.r a)) σ.Q := of fun l => ψ A a (y (l + 1))
def exists_monic_division_degree_bound (y : ℕ → WittCoordinateLift D) (i : Fin (A.r a)) (z : WittCoordinateLift D) : σ.Q := ((exists_fraction_of_adjoin_eq A a y).updateRow i (ψ A a z)).det
def siegel_lattice_integrality (y : ℕ → WittCoordinateLift D) (i j : Fin (A.r a)) (z : WittCoordinateLift D) : Fin 2 → σ.Q := ![exists_monic_division_degree_bound A a y i z * exists_monic_division_degree_bound A a y j (y 0), exists_monic_division_degree_bound A a y i (y 0) * exists_monic_division_degree_bound A a y j z]
theorem division_bound_smul (y : ℕ → WittCoordinateLift D) (i) (c : σ.Q) (z : WittCoordinateLift D) : exists_monic_division_degree_bound A a y i (c • z) = c ^ (A.e + 1 + a) * exists_monic_division_degree_bound A a y i z := by
  rw [exists_monic_division_degree_bound, show ψ A a (c • z) = c ^ (A.e + 1 + a) • ψ A a z from _root_.funext fun k => eval2_smul_of_is_homogeneous (A.hom a k) c z, det_updateRow_smul, exists_monic_division_degree_bound]
theorem lifted_derivative_eq (y : ℕ → WittCoordinateLift D) (i : Fin (A.r a)) (n : ℕ) :
    (of fun k : Fin (A.r a) => ψ A a (y (if k = i then n else k.1 + 1))).det = exists_monic_division_degree_bound A a y i (y n) :=
  congrArg det (Matrix.ext fun k l => by by_cases e : k = i <;> simp [exists_fraction_of_adjoin_eq, updateRow_apply, e])
theorem diagonal_normalization_apply (y : ℕ → WittCoordinateLift D) (z : WittCoordinateLift D) : (diagonal (fun i => (exists_monic_division_degree_bound A a y i (y 0))⁻¹) * (exists_fraction_of_adjoin_eq A a y)ᵀ.adjugate) *ᵥ ψ A a z =
    fun i => (exists_monic_division_degree_bound A a y i (y 0))⁻¹ * exists_monic_division_degree_bound A a y i z := by
  rw [← mulVec_mulVec, ← cramer_eq_adjugate_mulVec]
  funext i
  rw [mulVec_diagonal, cramer_transpose_apply]
  rfl
theorem recursive_weight_eq_zero {v : Fin 2 → σ.Q} (h : ∀ t : ℕ, ∀ᶠ s in σ.U, affineHeight_1 (fun k => σ.rep (v k) s) ≤ 1 / ((t : ℝ) + 1) * σ.J s) : σ.recursive_weight_bound v = 0 := by
  refine le_zero_iff.1 (ENNReal.le_of_forall_pos_le_add fun ε e _ => ?_)
  obtain ⟨t, u⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε from e)
  rw [RationalUltrascale.recursive_weight_bound]
  simpa [RationalUltrascale.projective_generator_bound_eq_one] using σ.filter_weight_le_of_eventually_le (p := 1) (g := σ.J) (C := 0) zero_le_one ε.coe_nonneg
    (((h t).and (σ.tendsto_div_zero_of_mul_lt_denominator.eventually_ge_atTop 0)).mono fun s v =>
      (one_mul _).trans_le (v.1.trans ((mul_le_mul_of_nonneg_right u.le v.2).trans_eq (add_zero _).symm)))
theorem ratio_pair_vanishing {u v u' v' : σ.Q} (p : u ≠ 0) (q : v ≠ 0) (h : σ.recursive_weight_bound ![u' * v, u * v'] = 0) : σ.recursive_weight_bound ![u⁻¹ * u', v⁻¹ * v'] = 0 := by
  rw [← σ.torsion_update_identity _ (mul_ne_zero p q), ← h]
  congr 1
  funext l
  fin_cases l <;> simp <;> field_simp
section
variable {T : Type} {y : (T → σ.Q) → ℕ → WittCoordinateLift D} {z : (T → σ.Q) → WittCoordinateLift D}
theorem coordinate_mem_polynomial_algebra (h : ∀ j, (fun x => z x j) ∈ polynomial_function_algebra σ T) (k) : (fun x => ψ A a (z x) k) ∈ polynomial_function_algebra σ T := by
  simpa only [ψ, aeval_map_algebraMap] using aeval_mem_polynomial_function_algebra h (map (algebraMap D.E σ.Q) (A.P a k))
theorem division_polynomial_mem (hy : ∀ n j, (fun x => y x n j) ∈ polynomial_function_algebra σ T) (h : ∀ j, (fun x => z x j) ∈ polynomial_function_algebra σ T) (i) :
    (fun x => exists_monic_division_degree_bound A a (y x) i (z x)) ∈ polynomial_function_algebra σ T := det_mem_polynomial_algebra fun l k => by
  simp only [updateRow_apply]
  split_ifs
  exacts [coordinate_mem_polynomial_algebra A a h k, coordinate_mem_polynomial_algebra A a (hy _) k]
end
variable {K : ℕ → IntermediateField D.E σ.Q} (local_congruence_of_intertwining : Monotone K) {y : ℕ → ℕ → WittCoordinateLift D}
  (h : ∀ l n, EtaleSolution D.I K 0 (Nat.pair l n) (y l n) ∧ y l n ∈ D.P)
include local_congruence_of_intertwining h
theorem interpolation_bound_of_height (l : ℕ) {ν : Fin (A.r a) → ℕ} (i : Function.Injective ν) : (of fun k => ψ A a (y l (ν k))).det ≠ 0 := by
  have := det_aeval_ne_zero_of_independent (P := fun k => map (algebraMap D.E σ.Q) (A.P a k)) (τ := fun k => Nat.pair l (ν k)) local_congruence_of_intertwining
    (fun _ _ e => i (Nat.pair_eq_pair.1 e).2) (fun k => (h l (ν k)).1)
    (fun k => ⟨mem_chain_matrix_iff_coeff.2 fun α => by rw [coeff_map]; exact (K 0).algebraMap_mem _, (A.hom a k).map _⟩) fun c q => _root_.funext fun k =>
      (Module.forall_dual_apply_eq_zero_iff D.E _).1 fun φ => Fintype.linearIndependent_iff.1 (A.ind a) (fun k => φ (c k))
        (((map_sum (Ideal.Quotient.mkₐ D.E D.J).toLinearMap _ _).trans (Finset.sum_congr rfl fun k _ =>
          (Ideal.Quotient.mkₐ D.E D.J).toLinearMap.map_smul (φ (c k)) (A.P a k))).symm.trans
          (Ideal.Quotient.eq_zero_iff_mem.2 (bounded_generated_family_transfer (D.transfer_definable_iff_from_distinguished_model.2.ge q) φ))) k
  simp only [aeval_map_algebraMap] at this
  exact this
theorem division_polynomial_ne_zero (l : ℕ) (i) {n : ℕ} (q : n = 0 ∨ A.r a < n) : exists_monic_division_degree_bound A a (y l) i (y l n) ≠ 0 :=
  (lifted_derivative_eq A a (y l) i n).symm.trans_ne <| interpolation_bound_of_height A a local_congruence_of_intertwining h l fun k k' e => by
    have := k.2
    have := k'.2
    by_cases u : k = i <;> by_cases v : k' = i <;> simp only [u, v, ite_true, ite_false] at e ⊢ <;> omega
theorem algebraic_independent_of_adjoin_eq_top {m : ℕ} (ν : Fin m → ℕ) : compatible_level_coordinates D.J D.κ fun l : Fin m => y l (ν l) := by
  have := D.prime
  obtain ⟨f, b⟩ := homogeneous_ideal_zero_condition D.dim D.hom (h 0 0).1.2.1 (h 0 0).1.2.2.1
  exact ⟨fun l => ⟨fun P q => (aeval_map_algebraMap σ.Q _ _).symm.trans ((h l (ν l)).1.2.1 _ q), 0, (h l (ν l)).1.2.2.1⟩,
    prime_ideal_transcendence_basis (τ := fun l : Fin m => Nat.pair l (ν l)) local_congruence_of_intertwining (fun _ _ e => Fin.ext (Nat.pair_eq_pair.1 e).1) (fun l => (h l (ν l)).1) D.dim D.hom D.transfer_definable_iff_from_distinguished_model.2 b⟩
theorem paired_frame_bound_of_det (det : modular_matrix_condition_4) {C₀ : ℝ≥0∞} (c : C₀ ≠ ⊤) (p : ∀ m, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) σ.Q, C.det ≠ 0 ∧
    ∀ x : Fin m → WittCoordinateLift D, (∀ i, x i ∈ D.P) → compatible_level_coordinates D.J D.κ x → σ.recursive_weight_bound (C *ᵥ exists_ring_model_of_product_independence (A.P a) x) ≤ C₀) (i j) {n : ℕ} (q : A.r a < n) :
    Tendsto (fun l => σ.recursive_weight_bound (siegel_lattice_integrality A a (y l) i j (y l n))) atTop (𝓝 0) := by
  refine ENNReal.tendsto_atTop_zero_of_tsum_ne_top (ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.natCast_ne_top (A.r a))) c) (ENNReal.tsum_le_of_sum_range_le (c := 2 * A.r a * C₀) fun m => ?_))
  obtain ⟨C, c0, p⟩ := p m
  let ν : Fin 2 × Fin (A.r a) → ℕ := fun t => if t = (0, i) then n else if t = (1, j) then 0 else t.2 + 1
  have e : ∀ k : Fin (A.r a), ν (0, k) = (if k = i then n else k.1 + 1) ∧ ν (1, k) = (if k = j then 0 else k.1 + 1) ∧
      ν (Equiv.swap (0, i) (1, j) (0, k)) = (if k = i then 0 else k.1 + 1) ∧
      ν (Equiv.swap (0, i) (1, j) (1, k)) = if k = j then n else k.1 + 1 := fun k =>
    ⟨by simp [ν], by simp [ν], by by_cases u : k = i <;> simp [ν, Equiv.swap_apply_def, u],
      by by_cases u : k = j <;> simp [ν, Equiv.swap_apply_def, u]⟩
  have := det σ _ m C (fun l t => ψ A a (y l (ν t))) (fun _ => Equiv.swap (0, i) (1, j)) C₀ c0 (fun l => by
    simp only [Fin.forall_fin_two, e, lifted_derivative_eq]
    exact ⟨⟨division_polynomial_ne_zero A a local_congruence_of_intertwining h l i (.inr q), division_polynomial_ne_zero A a local_congruence_of_intertwining h l i (.inl rfl)⟩, division_polynomial_ne_zero A a local_congruence_of_intertwining h l j (.inl rfl), division_polynomial_ne_zero A a local_congruence_of_intertwining h l j (.inr q)⟩)
    fun t => p _ (fun l => (h l _).2) (algebraic_independent_of_adjoin_eq_top local_congruence_of_intertwining h fun l => ν (t l))
  simp only [Fin.prod_univ_two, e, lifted_derivative_eq] at this
  rwa [Finset.sum_range]
omit local_congruence_of_intertwining h

set_option maxHeartbeats 400000 in
theorem valuation_subfield_criterion : real_complex_compatibility_of_chordal_data := fun iterated_ratio_analytic_criterion sat det projection_eq_of_bracket_eq_zero σ D => by
  obtain ⟨A, C₀, c0, p⟩ := projection_eq_of_bracket_eq_zero σ D
  choose N m m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply using exists_integer_basis_of_coeff_bound D.I
  obtain ⟨K, z, local_congruence_of_intertwining, com_109, h⟩ := value_direct_sum_ge_log_card (D := D) iterated_ratio_analytic_criterion sat (Set.countable_range fun t : (Σ e, Fin (N e)) × (Fin (D.M + 1) →₀ ℕ) =>
    (m t.1.1 t.1.2).coeff t.2)
  let R := A.r 0 + A.r 1 + 1
  have hR : ∀ a n, A.r a < R + n := Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  let g : Bool → WittCoordinateLift D → WittCoordinateLift D := fun b x => cond b (cont_diff_at_complex_linear_apply D.F x) x
  obtain ⟨x, q⟩ := exists_common_solution_of_finite_satisfiability sat (S := fun (t : ℕ × ℕ) (x : ℕ × Fin (D.M + 1) → σ.Q) => (x.curry (R + t.1) ∈ D.P ∧
      ¬ (of fun (l : Fin (N t.1)) k => aeval (x.curry (R + l)) (m t.1 k)).det = 0) ∧ ∀ a, ¬ (exists_fraction_of_adjoin_eq A a x.curry).det = 0 ∧ ∀ i,
        ¬ exists_monic_division_degree_bound A a x.curry i (x.curry 0) = 0 ∧ ∀ b, ¬ exists_monic_division_degree_bound A a x.curry i (g b (x.curry (R + t.1))) = 0 ∧ ∀ j, ∀ᶠ s in σ.U,
          affineHeight_1 (fun k => σ.rep (siegel_lattice_integrality A a x.curry i j (g b (x.curry (R + t.1))) k) s) ≤ 1 / ((t.2 : ℝ) + 1) * σ.J s) (fun t => by
    have u : ∀ n j, (fun x : ℕ × Fin (D.M + 1) → σ.Q => x.curry n j) ∈ polynomial_function_algebra σ _ := fun n j => coordinate_mem_polynomial_algebra_1 (n, j)
    have v : ∀ b j, (fun x : ℕ × Fin (D.M + 1) → σ.Q => g b (x.curry (R + t.1)) j) ∈ polynomial_function_algebra σ _ :=
      Bool.forall_bool.2 ⟨u _, fun j => aeval_mem_polynomial_function_algebra (u _) _⟩
    exact ((closed_condition_of_polynomial_map D.toFermionicVacuumRelations (u _)).eve_100 (polynomial_zero_set_condition (det_mem_polynomial_algebra fun l k => aeval_mem_polynomial_function_algebra (u _) _)).prime_power_window_not).eve_100 (.all fun a =>
      (polynomial_zero_set_condition (det_mem_polynomial_algebra fun l k => coordinate_mem_polynomial_algebra A a (u _) k)).prime_power_window_not.eve_100 (.all fun i => (polynomial_zero_set_condition (division_polynomial_mem A a u (u 0) i)).prime_power_window_not.eve_100 (.all fun b =>
        (polynomial_zero_set_condition (division_polynomial_mem A a u (v b) i)).prime_power_window_not.eve_100 (.all fun j => ultrafilter_relation_transfer (Fin.forall_fin_two.2
          ⟨mul_mem (division_polynomial_mem A a u (v b) i) (division_polynomial_mem A a u (u 0) j), mul_mem (division_polynomial_mem A a u (u 0) i) (division_polynomial_mem A a u (v b) j)⟩)
            fun s w => affineHeight_1 w ≤ 1 / ((t.2 : ℝ) + 1) * σ.J s))))) fun s => by
    have h0 := fun l n => h (Nat.pair l n)
    refine (((eventually_all_finset s).2 fun t _ => ?_ : ∀ᶠ l in atTop, _).exists).elim fun l u =>
      ⟨Function.uncurry fun n => z (Nat.pair l n), u⟩
    simp only [Function.curry_uncurry]
    refine (Eventually.of_forall fun l => ⟨(h _).2, det_aeval_ne_zero_of_independent (τ := fun k : Fin (N t.1) => Nat.pair l (R + k)) local_congruence_of_intertwining
      (fun _ _ e => Fin.ext (Nat.add_left_cancel (Nat.pair_eq_pair.1 e).2))
      (fun k => (h0 l (R + k)).1) (fun k => ⟨mem_chain_matrix_iff_coeff.2 fun α => com_109 ⟨(⟨_, k⟩, α), rfl⟩, m1 _ k⟩) (dot_product_singleton_words _)⟩).and (eventually_all.2 fun a =>
        (Eventually.of_forall fun l => interpolation_bound_of_height A a local_congruence_of_intertwining h0 l fun _ _ e => Fin.ext (Nat.succ_injective e)).and (eventually_all.2 fun i =>
          (Eventually.of_forall fun l => division_polynomial_ne_zero A a local_congruence_of_intertwining h0 l i (.inl rfl)).and (eventually_all.2 fun b => ?_)))
    choose c c1 c2 using show ∀ n, ∃ c : σ.Q, c ≠ 0 ∧ EtaleSolution D.I K 0 n (c • g b (z n)) ∧ c • g b (z n) ∈ D.P from fun n => by
      cases b
      exacts [⟨1, one_ne_zero, by rw [one_smul]; exact h n⟩, rational_functions_take_values_comp_spec iterated_ratio_analytic_criterion (h n).1 (h n).2]
    let y : ℕ → ℕ → WittCoordinateLift D := fun l n => if n = R + t.1 then c (Nat.pair l n) • g b (z (Nat.pair l n)) else z (Nat.pair l n)
    have hy : ∀ l n, EtaleSolution D.I K 0 (Nat.pair l n) (y l n) ∧ y l n ∈ D.P := fun l n => by
      simp only [y]
      split_ifs
      exacts [c2 _, h _]
    have e1 : ∀ l, exists_monic_division_degree_bound A a (y l) = exists_monic_division_degree_bound A a fun n => z (Nat.pair l n) := fun l => funext₂ fun i w => by
      rw [exists_monic_division_degree_bound, exists_monic_division_degree_bound, show exists_fraction_of_adjoin_eq A a (y l) = _ from congrArg of (_root_.funext fun k => congrArg (ψ A a) (ite_eq_right (by
        have := hR a t.1
        have : A.r a + 1 ≤ R := by fin_cases a <;> simp [R] <;> omega
        omega))), exists_fraction_of_adjoin_eq]
    have e2 : ∀ l, y l 0 = z (Nat.pair l 0) := fun l => ite_eq_right (by omega)
    have spe_100 : ∀ l, y l (R + t.1) = _ := fun l => ite_eq_left rfl
    refine (Eventually.of_forall fun l => right_ne_zero_of_mul (by
      rw [← division_bound_smul, ← spe_100, ← e1]; exact division_polynomial_ne_zero A a local_congruence_of_intertwining hy l i (.inr (hR a _)))).and (eventually_all.2 fun j =>
        ((paired_frame_bound_of_det A a local_congruence_of_intertwining hy det c0 (p a) i j (hR a t.1)).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 Nat.one_div_pos_of_nat))).mono
          fun l u => σ.eventually_le_of_normalized_bound_lt (((σ.torsion_update_identity _ (pow_ne_zero (A.e + 1 + a) (c1 (Nat.pair l (R + t.1))))).symm.trans
            (congrArg σ.recursive_weight_bound ?_)).trans_lt u))
    simp [siegel_lattice_integrality, e1, e2, spe_100, division_bound_smul, mul_assoc, mul_left_comm]
  generalize x.curry = y at q
  refine ⟨A, fun a => diagonal (fun i => (exists_monic_division_degree_bound A a y i (y 0))⁻¹) * (exists_fraction_of_adjoin_eq A a y)ᵀ.adjugate, Set.range fun n => y (R + n), fun a => ?_,
    fun G e u v => by_contra fun w => v ?_, ?_⟩
  · rw [det_mul, det_diagonal, det_adjugate, det_transpose]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (((q 0).2 a).2 i).1) (pow_ne_zero _ ((q 0).2 a).1)
  · obtain ⟨c, u⟩ := ad_cube_apply_eq_ad_apply e G u
    obtain rfl := eq_zero_of_mulVec_eq_zero (v := c) (q (e, 0)).1.2 (_root_.funext fun l => by
      have : aeval (y (R + l)) _ = 0 := (q (l, 0)).1.1.2.1 u
      rw [map_sub, show aeval (y (R + l)) G = 0 from not_not.1 fun n => w ⟨_, ⟨l, rfl⟩, n⟩] at this
      simpa [mulVec, dotProduct, mul_comm] using this)
    simpa using u
  rintro _ ⟨n, rfl⟩
  refine ⟨(q (n, 0)).1.1, fun a w u => ?_⟩
  obtain ⟨b, rfl⟩ : ∃ b, w = g b (y (R + n)) := u.elim (⟨false, ·⟩) (⟨true, ·⟩)
  have k := fun i => ((q (n, 0)).2 a).2 i
  exact (congrArg σ.recursive_weight_bound (diagonal_normalization_apply A a y _)).trans (adjoint_residue_eq_zero (fun i => mul_ne_zero (inv_ne_zero (k i).1) ((k i).2 b).1) fun i j =>
    ratio_pair_vanishing (k i).1 (k j).1 (recursive_weight_eq_zero fun t => ((((q (n, t)).2 a).2 i).2 b).2 j))
end
end ValuedFieldExtensions_3.ValuationPullbackBounds
