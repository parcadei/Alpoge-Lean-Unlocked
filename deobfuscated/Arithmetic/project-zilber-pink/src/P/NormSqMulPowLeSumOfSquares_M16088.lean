import P.FermionicVacuumRelations_M45729
import P.TranscendenceUnderAlgebraicExtension_M57786
import P.Matrix_Norm_M80521
import P.AnalyticRealEstimate_M06464

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PolynomialMethods.Z.LocalAnalyticFunctions
open Matrix Complex MvPolynomial Filter Topology Metric finite_scale_index finite_scale_index.H finite_scale_index.Z finite_scale_index.Z.canonical_transform
open finite_scale_index.analytic_on_complex_ball (differential_height_family_condition sum_100 smooth_continuity_condition_2)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
section
variable {N d d' : ℕ} {f g : (Fin N → ℂ) → ℂ} {κ : Type} [Fintype κ] [DecidableEq κ] {M M' : (Fin N → ℂ) → Matrix κ κ ℂ}
def BoundedMatrixComparison (d : ℕ) (f : (Fin N → ℂ) → ℂ) : Prop := ∃ P : MvPolynomial (Fin N) ℂ, P.totalDegree ≤ d ∧ ∀ v, f v = eval v P
theorem BoundedMatrixComparison.const (a : ℂ) : BoundedMatrixComparison (N := N) d fun _ => a := ⟨C a, (totalDegree_C a).trans_le d.zero_le, fun _ => (eval_C _).symm⟩
theorem BoundedMatrixComparison.exists_complex_lattice_realization (j : Fin N) : BoundedMatrixComparison 1 fun v => v j := ⟨X j, (totalDegree_X j).le, fun _ => (eval_X _).symm⟩
theorem BoundedMatrixComparison.mono (h : BoundedMatrixComparison d f) (l : d ≤ d') : BoundedMatrixComparison d' f := h.imp fun _ a => ⟨a.1.trans l, a.2⟩
theorem BoundedMatrixComparison.add : BoundedMatrixComparison d f → BoundedMatrixComparison d g → BoundedMatrixComparison d fun v => f v + g v := fun ⟨P, a, b⟩ ⟨Q, a', b'⟩ =>
  ⟨P + Q, (totalDegree_add _ _).trans (max_le a a'), fun v => by rw [map_add, ← b, ← b']⟩
theorem BoundedMatrixComparison.mul : BoundedMatrixComparison d f → BoundedMatrixComparison d' g → BoundedMatrixComparison (d + d') fun v => f v * g v := fun ⟨P, a, b⟩ ⟨Q, a', b'⟩ =>
  ⟨P * Q, (totalDegree_mul _ _).trans (add_le_add a a'), fun v => by rw [map_mul, ← b, ← b']⟩
theorem BoundedMatrixComparison.pol_100 {ι : Type} (T : Finset ι) {f : ι → (Fin N → ℂ) → ℂ} (h : ∀ j, BoundedMatrixComparison d (f j)) : BoundedMatrixComparison d fun v => ∑ j ∈ T, f j v := by
  induction T using Finset.cons_induction with
  | empty => exact .const 0
  | cons a T n ih => simpa only [Finset.sum_cons] using (h a).add ih
theorem BoundedMatrixComparison.witt_filtration_finset_prod {ι : Type} (T : Finset ι) {f : ι → (Fin N → ℂ) → ℂ} (h : ∀ j, BoundedMatrixComparison d (f j)) :
    BoundedMatrixComparison (T.card * d) fun v => ∏ j ∈ T, f j v := by
  induction T using Finset.cons_induction with
  | empty => exact .const 1
  | cons a T n ih => simpa only [Finset.prod_cons, Finset.card_cons, add_one_mul, add_comm] using (h a).mul ih
def PadicComplexRealization (d : ℕ) (M : (Fin N → ℂ) → Matrix κ κ ℂ) : Prop := ∀ i j, BoundedMatrixComparison d fun v => M v i j
omit [Fintype κ] [DecidableEq κ] in
theorem PadicComplexRealization.const (a : Matrix κ κ ℂ) : PadicComplexRealization (N := N) d fun _ => a := fun _ _ => .const _
omit [Fintype κ] [DecidableEq κ] in
theorem PadicComplexRealization.add (h : PadicComplexRealization d M) (h' : PadicComplexRealization d M') : PadicComplexRealization d fun v => M v + M' v := fun i j => (h i j).add (h' i j)
omit [DecidableEq κ] in
theorem PadicComplexRealization.mul (h : PadicComplexRealization d M) (h' : PadicComplexRealization d' M') : PadicComplexRealization (d + d') fun v => M v * M' v := fun i j => .pol_100 _ fun k => (h i k).mul (h' k j)
theorem PadicComplexRealization.det (h : PadicComplexRealization d M) : BoundedMatrixComparison (Fintype.card κ * d) fun v => (M v).det := by
  simp only [det_apply']
  exact .pol_100 _ fun σ => ((BoundedMatrixComparison.const (d := 0) _).mul (.witt_filtration_finset_prod _ fun k => h (σ k) k)).mono (zero_add _).le
theorem BoundedMatrixComparison.pow_mul_mem_of_span_mul_le (h : BoundedMatrixComparison d f) {W : Type} (c : W → Fin N → ℂ) :
    f ∘ c ∈ Submodule.span ℂ (Set.range fun (μ : Fin N → Fin (d + 1)) x => ∏ j, c x j ^ (μ j : ℕ)) := by
  obtain ⟨P, a, b⟩ := h
  rw [show f ∘ c = ∑ m ∈ P.support, P.coeff m • fun x => ∏ j, c x j ^ m j from funext fun x =>
    (b _).trans ((eval_eq' _ _).trans (by rw [Finset.sum_apply]; rfl))]
  exact Submodule.sum_mem _ fun m e => Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun j => ⟨m j, Nat.lt_succ_of_le
    (((monomial_le_degreeOf j e).trans (degreeOf_le_totalDegree P j)).trans a)⟩, rfl⟩)
theorem elliptic_relation_descent {W : Type} (c : W → Fin N → ℂ) {ρ : ℕ} {f : Fin ρ → W → ℂ} (l : LinearIndependent ℂ f)
    (h : ∀ a, ∃ g, BoundedMatrixComparison d g ∧ f a = g ∘ c) : ρ ≤ (d + 1) ^ N := by
  classical
  have := linearIndependent_le_span' _ l _ (Set.range_subset_iff.2 fun a => let ⟨_, p, e⟩ := h a; e ▸ p.pow_mul_mem_of_span_mul_le c)
  rw [Cardinal.mk_fin, Nat.cast_le] at this
  exact this.trans ((Fintype.card_range_le _).trans_eq (by simp))
theorem tower_constants_le_ack {a x : ℕ} (h : a ≤ 2 ^ (2 * (x + 2) ^ 2)) : a ≤ ack 6 x := by
  have k : 2 * (x + 2) ^ 2 + 2 ≤ 2 ^ (x + 1 + 3) := by
    clear h
    induction x with
    | zero => norm_num
    | succ x ih => rw [show 2 ^ (x + 1 + 1 + 3) = 2 ^ (x + 1 + 3) * 2 from pow_succ _ _]; generalize 2 ^ (x + 1 + 3) = y at ih; nlinarith [Nat.zero_le (x * x)]
  refine (((ack_ack_lt_ack_max_add_two 3 3 (x + 1)).le.trans (ack_succ_right_le_ack_succ_left 5 x)).trans' ?_)
  have := Nat.pow_le_pow_right two_pos k
  have p : 0 < 2 ^ (2 * (x + 2) ^ 2) := by positivity
  have q : 0 < (x + 2) ^ 2 := by positivity
  rw [pow_add] at this
  rw [ack_three, ack_three, Nat.sub_add_cancel (by omega)]
  omega
end

theorem period_index_le_exp {D : IsHypersurfacePresentation} (c : HomogeneousConePresentation D) : c.N ≤ D.n := by
  simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1
theorem automorphy_factor_factors_through {D : IsHypersurfacePresentation} (c : HomogeneousConePresentation D) (g : transform_compatible D.n ℂ) : ∃ f, BoundedMatrixComparison (D.n * 2) f ∧ ∀ y ∈ D.X, D.automorphy_factor_pow_ne_zero_and_continuous g y = f (c.cd y) := by
  have a : PadicComplexRealization 1 fun v => ad D.L ℂ (c.B *ᵥ v) := fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mulVec, dotProduct]
    exact .pol_100 _ fun k => BoundedMatrixComparison.mul (d := 1) (d' := 0) (.pol_100 _ fun l => BoundedMatrixComparison.mul (d := 0) (d' := 1) (.const _) (.exists_complex_lattice_realization l)) (.const _)
  have b : PadicComplexRealization 2 fun v => D.e2 (c.B *ᵥ v) := ((PadicComplexRealization.const 1).add fun i j => (a i j).mono one_le_two).add fun i j => by
    simp only [sq]
    exact BoundedMatrixComparison.mul (d := 0) (d' := 2) (.const _) (a.mul a i j)
  exact ⟨_, ((((PadicComplexRealization.const (d := 0) (D.exi_101 D.y₀ * g)).mul b).mul (PadicComplexRealization.const (d := 0) (D.exi_101 D.y₀))).add
    (.const (1 - D.exi_101 D.y₀))).det.mono (by rw [Fintype.card_fin]), fun y hy => by rw [(c.bij.2 y hy).2.2]; rfl⟩
theorem exists_integer_basis_of_coeff_bound {D : IsHypersurfacePresentation} (c : HomogeneousConePresentation D) {W : Set (complex_coordinate_condition D.n ℝ)} (h : W ⊆ D.X) {ρ : ℕ} {g : Fin ρ → transform_compatible D.n ℂ}
    (i : ∀ b : Fin ρ → ℂ, (∀ x ∈ W, ∑ a, b a * D.automorphy_factor_pow_ne_zero_and_continuous (g a) x = 0) → b = 0) : ρ ≤ A 1 D.n := by
  have l : LinearIndependent ℂ fun a (x : W) => D.automorphy_factor_pow_ne_zero_and_continuous (g a) x := Fintype.linearIndependent_iff.2 fun b z =>
    congrFun (i b fun x m => (Finset.sum_apply (⟨x, m⟩ : W) _ fun a => b a • fun x : W => D.automorphy_factor_pow_ne_zero_and_continuous (g a) x).symm.trans (congrFun z _))
  have n := period_index_le_exp c
  refine tower_constants_le_ack ((elliptic_relation_descent (fun x : W => c.cd x) l fun a => (automorphy_factor_factors_through c (g a)).imp fun f p =>
    ⟨p.1, funext fun x => p.2 x (h x.2)⟩).trans ?_)
  exact (Nat.pow_le_pow_left (Nat.succ_le_of_lt Nat.lt_two_pow_self) _).trans
    ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right two_pos (by nlinarith)))
theorem modular_matrix_size_bound (N i : ℕ) : ∀ b, box_divisibility_of_separation N i b ≤ 4 ^ i * (N + i + b + 2) := by
  induction i with
  | zero => exact fun b => by rw [box_divisibility_of_separation]; omega
  | succ i ih =>
    intro b
    have := ih (2 * b + 2)
    have := Nat.le_mul_of_pos_left (N + i + b) (Nat.pow_pos (n := i) four_pos)
    rw [box_divisibility_of_separation, pow_succ]
    generalize 4 ^ i = y at *
    nlinarith [Nat.zero_le (y * N), Nat.zero_le (y * i), Nat.zero_le (y * b)]
theorem analytic_projection_estimate (i N : ℕ) : ∃ c ≤ 4 ^ i * (N + i + 1 + 2), ∀ s (A : BoundedProjectionData s → Fin s → BoundedProjectionData s) p (z : BoundedProjectionData s → BoundedProjectionData N) (r B x : ℝ),
    AnalyticAt ℂ A p → AnalyticAt ℂ z p → 0 < r → r ≤ 1 → 1 ≤ B → 1 ≤ x → ∀ F : BoundedProjectionData N → ℂ, AnalyticOnNhd ℂ F (ball (z p) r) →
      (∀ v ∈ ball (z p) r, ‖F v‖ ≤ B) → (∀ j, projection_growth_bound A i (fun w => z w j - z p j) p x) →
        projection_growth_bound A i (fun w => F (z w)) p ((2 * B * x / r) ^ c) := ⟨_, modular_matrix_size_bound N i 1, fun s A p z r B x hA hz tendsto_inv_pow_at_top_zero r1 vector_submodule_of_matrix x1 => by
  have e : r * (2 * B * x / r) ^ 1 = 2 * B * x := by rw [pow_one, mul_div_cancel₀ _ tendsto_inv_pow_at_top_zero.ne']
  have l : 2 * B * x ≤ (2 * B * x / r) ^ 1 := (le_div_self (by positivity) tendsto_inv_pow_at_top_zero r1).trans_eq (pow_one _).symm
  have hK : 2 ≤ 2 * B * x / r := le_trans (by nlinarith) (l.trans_eq (pow_one _))
  have a1 := e.ge.trans' (show 1 ≤ _ by nlinarith)
  have a2 := l.trans' (show B ≤ _ by nlinarith)
  have a3 := l.trans' (show x ≤ _ by nlinarith)
  exact fun F a b c => (analytic_composition_bound hK hA hz tendsto_inv_pow_at_top_zero a1 a (fun v m => (b v m).trans a2) fun j => ⟨(analyticAt_pi_iff.1 hz j).sub
    analyticAt_const, fun l e => (c j l e).trans a3⟩).2⟩
theorem norm_sq_mul_pow_le_sum_of_squares {N n s i c : ℕ} (h : N ≤ n) (l : c ≤ 4 ^ i * (N + i + 1 + 2)) : c * Fintype.card (LabelledRowArray s i) * 2 ≤ A 2 (s + i + n) := by
  refine (tower_constants_le_ack ?_).trans (lt_ack_right 6 _).le
  have k : Fintype.card (LabelledRowArray s i) ≤ (i + 1) ^ s := (Fintype.card_subtype_le _).trans_eq (by simp)
  calc _ ≤ (2 ^ 2) ^ i * 2 ^ (N + i + 1 + 2) * (2 ^ i) ^ s * 2 ^ 1 := Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (l.trans (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le))
        (k.trans (Nat.pow_le_pow_left (Nat.succ_le_of_lt Nat.lt_two_pow_self) _)))
    _ ≤ _ := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right two_pos (by nlinarith)
theorem move {D : IsHypersurfacePresentation} {U y₁ y₂} (h : D.lie_subspace_compatible U y₁) (m : y₂ ∈ D.analytic_sequence_of_auxiliary_hypotheses U y₁) : D.lie_subspace_compatible U y₂ ∧ D.analytic_sequence_of_auxiliary_hypotheses U y₁ = D.analytic_sequence_of_auxiliary_hypotheses U y₂ :=
  ⟨⟨m.1, h.2.1, fun x e => by
    rw [← sub_add_cancel y₂ y₁, L.ad_add_3, add_mulVec]
    exact add_mem (L.lie_sub_of_sub h.2.1 _ m.2 _ (L.rational_cast_mem_real_span e)) (h.2.2 x e)⟩, Set.ext fun y => and_congr_right fun _ => by
      rw [← sub_add_sub_cancel y y₂ y₁]; exact (derivation_residue_set U).add_mem_iff_left m.2⟩

set_option maxHeartbeats 400000 in
theorem finite_analytic_of_smooth (cn : smooth_continuity_condition_2) : number_field_absolute_condition_1 := fun D c U y₀ hU₀ => by
  obtain ⟨d, Q, hQ⟩ := exists_bounded_automorphy_polynomial c
  obtain ⟨ρ, g, g1, g2⟩ := exists_local_function_basis c (W := D.analytic_sequence_of_auxiliary_hypotheses U y₀) fun _ => And.left
  refine ⟨ρ, exists_integer_basis_of_coeff_bound c (fun _ => And.left) g1, g, g1, fun y₁ m₁ s i ρ' σ P => ?_⟩
  obtain ⟨hU, log_104⟩ := move hU₀ m₁
  rw [log_104] at g1 g2 ⊢
  have integral_of_derivation_valuation_bounds := PolynomialDifferentials_2.analytic_real_estimate
  obtain ⟨c1, -, -, -, _, _, c2, -⟩ := cn D
  obtain ⟨n, hn, analytic_bound_of_sum⟩ := analytic_projection_estimate i c.N
  have pa : ∀ (P : is_polynomial_map c.N) v, AnalyticAt ℂ (eval · P) v := fun P v => AnalyticOnNhd.eval_mvPolynomial P v trivial
  obtain ⟨r, tendsto_inv_pow_at_top_zero, r1, hr⟩ : ∃ r > 0, r ≤ 1 ∧ ball (c.cd y₁) r ⊆ c.Ω := by
    obtain ⟨r, a, b⟩ := isOpen_iff.1 c.op.1 _ (c.bij.2 _ hU.1).1
    exact ⟨min r 1, lt_min a one_pos, min_le_right _ _, (ball_subset_ball (min_le_left _ _)).trans b⟩
  obtain ⟨B, vector_submodule_of_matrix, hB⟩ : ∃ B ≥ 1, ∀ v ∈ c.Ω, ∀ j, ‖eval v (Sum.elim (fun a => Q (g a)) P j)‖ ≤ B := by
    obtain ⟨B, h⟩ := c.op.2.2.1.isCompact_closure.exists_bound_of_continuousOn
      (continuousOn_pi.2 fun j v _ => (pa (Sum.elim (fun a => Q (g a)) P j) v).continuousAt.continuousWithinAt)
    exact ⟨max B 1, le_max_right _ _, fun v m j => le_max_of_le_left ((norm_le_pi_norm _ j).trans (h v (subset_closure m)))⟩
  have differential_field_condition_11 : B ≤ 2 ^ d * B := le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)
  have hb := norm_sq_mul_pow_le_sum_of_squares (period_index_le_exp c) hn (s := s)
  generalize hk : Fintype.card (LabelledRowArray s i) = k at hb
  refine ⟨(k.factorial * (2 * (2 ^ d * B) / r) ^ (n * k)) ^ 2 / sum_100 D y₁ ^ ρ, n * k * 2, hb, fun y hy => ?_⟩
  obtain ⟨t, bounded_relation_complexity_of_section_coordinate, tt, rfl, exists_ring_maps_with_nilpotent_images⟩ := PolynomialDifferentials_2.mid D U y₁ hU y hy
  refine ⟨t, bounded_relation_complexity_of_section_coordinate, tt, rfl, fun z w A x hz hA e ev x1 hj => ?_⟩
  have t2 : ∀ x, t *ᵥ t *ᵥ x = x := fun x => by rw [mulVec_mulVec, tt, one_mulVec]
  have co := fun x hx => c1 _ (PolynomialDifferentials_2.product_automorphism_of_real_1 bounded_relation_complexity_of_section_coordinate.1) x hx _ (PolynomialDifferentials_2.real_pair_transform_of_mul_vec bounded_relation_complexity_of_section_coordinate hx)
  choose M hM using fun a => g2 (g a * t.map ofReal)
  have M2 : of M * of M = 1 := Matrix.ext fun a => congrFun (sub_eq_zero.1 (g1 ((of M * of M) a - (1 : transform_compatible ρ ℂ) a) fun x hx => by
    have := (co x hx.1).2.1 (g a * t.map ofReal)
    rw [mul_assoc, PolynomialDifferentials_2.map_of_real_mul_eq_one tt, mul_one, hM a _ (exists_ring_maps_with_nilpotent_images x hx), Finset.sum_mul] at this
    simp only [mul_assoc, ← (co x hx.1).2.1, hM _ x hx, Finset.mul_sum] at this
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.mul_apply, of_apply, Finset.sum_mul, mul_assoc, Matrix.one_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact sub_eq_zero.2 (Finset.sum_comm.trans this.symm)))
  have FreeGradedGenerators : ‖(of M).det‖ ^ 2 = 1 := by rw [sq, ← norm_mul, ← det_mul, M2, det_one, norm_one]
  obtain ⟨eventually_eq_of_equal_invariants, -, derivation_coordinate_eq_sum⟩ := co y₁ hU.1
  rw [show (t.map ofReal).map star = t.map ofReal from Matrix.ext fun _ _ => conj_ofReal _, mul_assoc,
    inv_eq_right_inv (PolynomialDifferentials_2.map_of_real_mul_eq_one tt), PolynomialDifferentials_2.map_of_real_mul_eq_one tt, mul_one] at derivation_coordinate_eq_sum
  have family_projection_1 : ρ ≠ 0 := by
    rintro rfl
    exact (g2 _).elim fun b h => eventually_eq_of_equal_invariants (h y₁ ⟨hU.1, by simp⟩)
  have h_loc_23573 := e ▸ (c.bij.2 _ hy.1).1
  have wed_100 := (integral_of_derivation_valuation_bounds D c t bounded_relation_complexity_of_section_coordinate _ h_loc_23573).1.fun_comp hz
  have v0 : c.cd (t *ᵥ c.pt (z w)) = c.cd y₁ := by rw [e, (c.bij.2 _ hy.1).2.1, t2]
  have h_loc_942 := hz.continuousAt.eventually (c.op.1.mem_nhds h_loc_23573)
  have q0 := (hQ (t.map ofReal)).2
  generalize hκ : D.automorphy_factor_pow_ne_zero_and_continuous (t.map ofReal) y₁ = κ at eventually_eq_of_equal_invariants derivation_coordinate_eq_sum
  obtain ⟨G, extend_with_witnesses, G2⟩ : ∃ G : Fin ρ ⊕ Fin ρ' → BoundedProjectionData c.N → ℂ, (∀ a, G (.inl a) = (eval · (Q (g a)))) ∧ ∀ b, G (.inr b) = fun v =>
    eval v (Q (t.map ofReal)) / κ * eval (c.cd (t *ᵥ c.pt v)) (P b) := ⟨Sum.elim _ _, fun _ => rfl, fun _ => rfl⟩
  have EquivariantPeriodMap : ∀ j, ∀ v ∈ ball (c.cd y₁) r, AnalyticAt ℂ (G j) v ∧ ‖G j v‖ ≤ 2 ^ d * B := by
    rintro (a | b) v m
    · exact extend_with_witnesses a ▸ ⟨pa _ _, (hB v (hr m) (.inl a)).trans differential_field_condition_11⟩
    rw [G2]
    refine ⟨(pa _ _).div_const.fun_mul ((pa _ _).fun_comp (integral_of_derivation_valuation_bounds D c t bounded_relation_complexity_of_section_coordinate v (hr m)).1), norm_mul_le_of_le ?_
      (hB _ (c.bij.2 _ (bounded_relation_complexity_of_section_coordinate.2 _ (c.bij.1 v (hr m)).1)).1 (.inr b))⟩
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 eventually_eq_of_equal_invariants), ← hκ, q0 _ hU.1]
    exact exists_embedding_transcendental_image (hQ _).1 (fun u m => by
      rw [← (c.bij.1 u (hr m)).2, ← q0 _ (c.bij.1 u (hr m)).1]; exact (co _ (c.bij.1 u (hr m)).1).1) m
  rw [← v0] at EquivariantPeriodMap hj
  have := analytic_family_comparison (h := fun w' => eval (c.cd (t *ᵥ c.pt (z w'))) (Q (t.map ofReal)) / κ) (f := exists_complementary_rank_minor c g P σ z)
    (g := fun μ w' => G (σ μ) (c.cd (t *ᵥ c.pt (z w')))) (M := (fromBlocks (κ⁻¹ • (of M)ᵀ) 0 0 1).submatrix σ σ) hA
    ((pa _ _).fun_comp wed_100).div_const (by rw [v0, ← q0 _ hU.1, hκ, div_self eventually_eq_of_equal_invariants]) (fun μ => by
      rw [exists_complementary_rank_minor]
      rcases σ μ with a | b
      · exact ((pa (Q (g a)) _).fun_comp hz).congr (h_loc_942.mono fun u m => by
          rw [Sum.elim_inl, (hQ _).2 _ (c.bij.1 _ m).1, (c.bij.1 _ m).2])
      · exact (pa _ _).fun_comp hz) (fun μ => ((EquivariantPeriodMap (σ μ) _ (mem_ball_self tendsto_inv_pow_at_top_zero)).1.comp_of_eq wed_100 rfl :)) ((ev.and h_loc_942).mono fun u m μ => by
      have a1 := exists_ring_maps_with_nilpotent_images _ m.1
      refine .trans ?_ (σ.sum_comp fun l => fromBlocks (κ⁻¹ • (of M)ᵀ) 0 0 1 l (σ μ) * G l (c.cd (t *ᵥ c.pt (z u)))).symm
      rw [exists_complementary_rank_minor, Fintype.sum_sum_type]
      simp only [extend_with_witnesses, G2, (c.bij.2 _ a1.1).2.1, t2, (c.bij.1 _ m.2).2, ← (hQ _).2 _ a1.1]
      rcases σ μ with a | b
      · have := ((co _ a1.1).2.1 (g a)).symm.trans (hM a _ a1)
        rw [t2] at this
        simp [mul_assoc, ← Finset.mul_sum, ← this]
        ring
      · simp [Matrix.one_apply]) fun μ => (analytic_bound_of_sum s A w _ r _ x hA wed_100 tendsto_inv_pow_at_top_zero r1 (differential_field_condition_11.trans' vector_submodule_of_matrix) x1) _ (fun v m => (EquivariantPeriodMap _ v m).1)
        (fun v m => (EquivariantPeriodMap _ v m).2) hj
  rw [hk, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_one, mul_one, det_smul, det_transpose, Fintype.card_fin, norm_mul,
    norm_pow, norm_inv, ← pow_mul] at this
  exact fin (norm_nonneg _) this FreeGradedGenerators derivation_coordinate_eq_sum (c2 _ hy.1).1 (c2 _ hy.1).2.1 (norm_pos_iff.2 eventually_eq_of_equal_invariants) family_projection_1

end PolynomialMethods.Z.LocalAnalyticFunctions
