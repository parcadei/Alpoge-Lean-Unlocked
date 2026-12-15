import P.TraceSpanOfPairedScalars_M62493

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis.A
open Matrix Filter Topology IsUltrametricDist finite_scale_index.L finite_scale_index.E.comm_ring_condition Module
open indexed_polynomial_row (polynomial_base recursive_degree_bound_1 weighted_integrality_condition)

section
variable {K M M' M'' : Type} [NormedField K] [NormedAddCommGroup M] [NormedSpace K M] [IsUltrametricDist M]
  [NormedAddCommGroup M'] [NormedSpace K M'] [NormedAddCommGroup M''] [NormedSpace K M''] {f g : End K M} {x y : M}
def OrthogonalParitySystem (f : End K M') : Prop := ∀ x, ‖f x‖ ≤ ‖x‖
def SubspaceDivisorData (f : End K M') (x : M') : Prop := Tendsto (fun k : ℕ => (f ^ k) x) atTop (𝓝 0)
section
omit [IsUltrametricDist M]
theorem OrthogonalParitySystem.mul (a : OrthogonalParitySystem f) (b : OrthogonalParitySystem g) : OrthogonalParitySystem (f * g) := fun x => (a _).trans (b x)
theorem OrthogonalParitySystem.pow (a : OrthogonalParitySystem f) (k : ℕ) : OrthogonalParitySystem (f ^ k) := by
  induction k with
  | zero => exact fun _ => le_rfl
  | succ k ih => rw [pow_succ]; exact ih.mul a
theorem SubspaceDivisorData.ev (h : SubspaceDivisorData f x) {ε : ℝ} (e : 0 < ε) : ∃ N, ∀ k ≥ N, ‖(f ^ k) x‖ ≤ ε :=
  (eventually_atTop.1 (NormedAddGroup.tendsto_nhds_zero.1 h ε e)).imp fun _ h k l => (h k l).le
theorem integral_mvpoly_mem_range (h : ∀ ε > 0, ∃ N, ∀ k ≥ N, ‖(f ^ k) x‖ ≤ ε) : SubspaceDivisorData f x := NormedAddGroup.tendsto_nhds_zero.2 fun ε e =>
  eventually_atTop.2 ((h _ (half_pos e)).imp fun _ h k l => (h k l).trans_lt (half_lt_self e))
theorem closure_inverse_power_eq (a : OrthogonalParitySystem f) {m : ℕ} (h : SubspaceDivisorData (f ^ m) x) : SubspaceDivisorData f x := integral_mvpoly_mem_range fun ε e => by
  obtain ⟨N, hN⟩ := h.ev e
  refine ⟨m * N, fun k l => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' l
  rw [pow_add, pow_mul]
  exact (a.pow j _).trans (hN N le_rfl)
theorem SubspaceDivisorData.mul (h : SubspaceDivisorData f x) (c : Commute g f) (a : OrthogonalParitySystem g) : SubspaceDivisorData (g * f) x := integral_mvpoly_mem_range fun ε e => (h.ev e).imp fun N h k l => by
  rw [c.mul_pow]; exact (a.pow k _).trans (h k l)
theorem SubspaceDivisorData.map (h : SubspaceDivisorData f x) (c : Commute f g) (a : OrthogonalParitySystem g) : SubspaceDivisorData f (g x) := integral_mvpoly_mem_range fun ε e => (h.ev e).imp fun N h k l => by
  rw [← End.mul_apply, (c.pow_left k).eq]; exact (a _).trans (h k l)
theorem SubspaceDivisorData.isolate_weight_component (h : SubspaceDivisorData f x) {c : K} (e : f x = c • x) (x0 : x ≠ 0) : ‖c‖ < 1 := by
  by_contra n
  obtain ⟨N, hN⟩ := h.ev (half_pos (norm_pos_iff.2 x0))
  have := hN N le_rfl
  rw [(End.HasEigenvector.pow_apply ⟨End.mem_eigenspace_iff.2 e, x0⟩ N), norm_smul, norm_pow] at this
  nlinarith [one_le_pow₀ (n := N) (not_lt.1 n), norm_pos_iff.2 x0]
variable (f) in
def exists_multiple_of_eigenvalue_mem : Submodule K M where
  carrier := {x | SubspaceDivisorData f x}
  add_mem' a b := by simpa only [SubspaceDivisorData, map_add, add_zero, Set.mem_setOf_eq] using Tendsto.add a b
  zero_mem' := by simpa only [SubspaceDivisorData, map_zero, Set.mem_setOf_eq] using tendsto_const_nhds
  smul_mem' c _ a := by simpa only [SubspaceDivisorData, map_smul, smul_zero, Set.mem_setOf_eq] using Tendsto.const_smul a c
end
theorem mem_product_fiber_iff : x ∈ exists_multiple_of_eigenvalue_mem f ↔ SubspaceDivisorData f x := Iff.rfl
theorem OrthogonalParitySystem.fg_adjoin_and_is_transcendence_basis (a : OrthogonalParitySystem f) {c : K} (h : ‖c‖ ≤ 1) : OrthogonalParitySystem (f - c • 1) := fun x =>
  norm_sub_le_of_ultrametric (a x) ((norm_smul_le c x).trans (mul_le_of_le_one_left (norm_nonneg _) h))
theorem exi_200 (T : ℕ → ℕ → M) (h : ∀ i j, f (T i j) = T (i + 1) j + T i (j + 1))
    (s : ∀ ε > 0, ∃ N, ∀ i j, N ≤ i ∨ N ≤ j → ‖T i j‖ ≤ ε) : SubspaceDivisorData f (T 0 0) := integral_mvpoly_mem_range fun ε e => by
  obtain ⟨N, hN⟩ := s ε e
  have k : ∀ k i j, N + N ≤ i + j + k → ‖(f ^ k) (T i j)‖ ≤ ε := fun k => by
    induction k with
    | zero => exact fun i j l => hN i j (by omega)
    | succ k ih => intro i j l; rw [pow_succ, End.mul_apply, h, map_add]; exact norm_add_le_of_ultrametric (ih _ _ (by omega)) (ih _ _ (by omega))
  exact ⟨N + N, fun j l => k j 0 0 (by omega)⟩
theorem SubspaceDivisorData.add (h : SubspaceDivisorData f x) (h' : SubspaceDivisorData g x) (c : Commute f g) (a : OrthogonalParitySystem f) (b : OrthogonalParitySystem g) : SubspaceDivisorData (f + g) x :=
  exi_200 (fun i j => (f ^ i * g ^ j) x) (fun i j => by
    rw [← End.mul_apply, add_mul, ← mul_assoc, ← pow_succ', ← mul_assoc, ← (c.pow_left i).eq, mul_assoc, ← pow_succ']; rfl) fun ε e => by
    obtain ⟨N, hN⟩ := h.ev e
    obtain ⟨N', hN'⟩ := h'.ev e
    refine ⟨N + N', fun i j l => l.elim (fun l => ?_) fun l => (a.pow i _).trans (hN' j (by omega))⟩
    rw [(c.pow_pow i j).eq]
    exact (b.pow j _).trans (hN i (by omega))
theorem SubspaceDivisorData.smooth_bilinear_compact_bound {f' : End K M'} {f'' : End K M''} {x : M'} {y : M''} (β : M' → M'' → M) (n : ∀ x y, ‖β x y‖ ≤ ‖x‖ * ‖y‖)
    (d : ∀ x y, f (β x y) = β (f' x) y + β x (f'' y)) (a : OrthogonalParitySystem f') (b : OrthogonalParitySystem f'') (h : SubspaceDivisorData f' x) (h' : SubspaceDivisorData f'' y) : SubspaceDivisorData f (β x y) :=
  exi_200 (fun i j => β ((f' ^ i) x) ((f'' ^ j) y)) (fun i j => by rw [d, pow_succ', pow_succ']; rfl) fun ε e => by
    have p : 0 < ‖x‖ + ‖y‖ + 1 := by positivity
    obtain ⟨N, hN⟩ := h.ev (div_pos e p)
    obtain ⟨N', hN'⟩ := h'.ev (div_pos e p)
    refine ⟨N + N', fun i j l => (n _ _).trans (le_of_le_of_eq (l.elim (fun l => ?_) fun l => ?_) (div_mul_cancel₀ ε p.ne'))⟩
    · exact mul_le_mul (hN i (by omega)) ((b.pow j y).trans (by linarith [norm_nonneg x])) (norm_nonneg _) (div_pos e p).le
    · rw [mul_comm]
      exact mul_le_mul (hN' j (by omega)) ((a.pow i x).trans (by linarith [norm_nonneg y])) (norm_nonneg _) (div_pos e p).le
theorem sum_range_eq_of_recurrence (a : OrthogonalParitySystem f) (c : ℕ → K) (c1 : ∀ i, ‖c i‖ ≤ 1) (m k : ℕ) : (∀ i < k, ‖c m - c i‖ = 1) → ∀ w : ℕ → M,
    (∀ i, SubspaceDivisorData (f - c i • 1) (w i)) → SubspaceDivisorData (f - c m • 1) (∑ i ∈ Finset.range k, w i) → ∑ i ∈ Finset.range k, w i = 0 := by
  have cm : ∀ i j, Commute (f - c i • 1) (f - c j • 1) := fun i j => ((Commute.refl f).sub_right ((Commute.one_right _).smul_right _)).sub_left
    ((Commute.one_left _).smul_left _)
  suffices ∀ k, (∀ i < k, ‖c m - c i‖ = 1) → ∃ g : End K M, OrthogonalParitySystem g ∧ (∀ j, Commute g (f - c j • 1)) ∧
      (∀ i < k, ∀ x, SubspaceDivisorData (f - c i • 1) x → SubspaceDivisorData g x) ∧ ∃ (d : K) (q : End K M), ‖d‖ = 1 ∧ OrthogonalParitySystem q ∧ (∀ j, Commute q (f - c j • 1)) ∧
        g + q * (f - c m • 1) = d • 1 from fun h w hw s => by
    obtain ⟨g, g1, g2, lift_compatibility_of_intertwining, d, q, d1, bracket_quadratic_form_le, definable_formula_exists_arrays, e⟩ := this k h
    have := SubspaceDivisorData.add (sum_mem (S := exists_multiple_of_eigenvalue_mem g) fun i m => lift_compatibility_of_intertwining i (Finset.mem_range.1 m) _ (hw i)) (s.mul (definable_formula_exists_arrays m) bracket_quadratic_form_le)
      (eq_sub_of_add_eq e ▸ ((Commute.one_left _).smul_left _).sub_left (Commute.refl _)) g1 (bracket_quadratic_form_le.mul (a.fg_adjoin_and_is_transcendence_basis (c1 m)))
    exact by_contra fun z => (this.isolate_weight_component (c := d) (by rw [e]; rfl) z).ne d1
  intro k
  induction k with
  | zero => exact fun _ => ⟨1, fun _ => le_rfl, fun _ => Commute.one_left _, fun _ l => absurd l (Nat.not_lt_zero _), 1, 0, norm_one,
      fun x => by simp, fun _ => Commute.zero_left _, by simp⟩
  | succ k ih =>
    intro h
    obtain ⟨g, g1, g2, lift_compatibility_of_intertwining, d, q, d1, bracket_quadratic_form_le, definable_formula_exists_arrays, e⟩ := ih fun i l => h i (by omega)
    refine ⟨g * (f - c k • 1), g1.mul (a.fg_adjoin_and_is_transcendence_basis (c1 k)), fun j => (g2 j).mul_left (cm k j), fun i l x hx => ?_, d * (c m - c k),
      q * (f - c k • 1) - d • 1, by rw [norm_mul, d1, h k k.lt_succ_self, one_mul], (bracket_quadratic_form_le.mul (a.fg_adjoin_and_is_transcendence_basis (c1 k))).fg_adjoin_and_is_transcendence_basis d1.le,
      fun j => ((definable_formula_exists_arrays j).mul_left (cm k j)).sub_left ((Commute.one_left _).smul_left _), ?_⟩
    · rcases (Nat.lt_succ_iff.1 l).eq_or_lt with rfl | l
      · exact hx.mul (g2 i) g1
      · rw [(g2 k).eq]; exact (lift_compatibility_of_intertwining i l x hx).mul (g2 k).symm (a.fg_adjoin_and_is_transcendence_basis (c1 k))
    · rw [sub_mul, mul_assoc, (cm k m).eq, ← mul_assoc, ← add_sub_assoc, ← add_mul, e, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul]
      module
end

section
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [NormedField K] [IsUltrametricDist K]
theorem exists_frame_change_det_automorphy {A : transform_compatible n K} {r : ℝ} (tendsto_inv_pow_at_top_zero : 0 ≤ r) (h : recursive_degree_bound_1 r A) (x : complex_coordinate_condition n K) : ‖A *ᵥ x‖ ≤ r * ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => show ‖∑ j, A i j * x j‖ ≤ _ from
    norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => (norm_mul_le _ _).trans
      (mul_le_mul (h i j) (norm_le_pi_norm x j) (norm_nonneg _) tendsto_inv_pow_at_top_zero)
theorem ad_mem_add_grade (x y : complex_coordinate_condition n K) : ‖ad L K x *ᵥ y‖ ≤ ‖x‖ * ‖y‖ := exists_frame_change_det_automorphy (norm_nonneg x) (fun i j => by
  rw [ad, Matrix.sum_apply]
  exact norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun k _ => (norm_mul_le _ _).trans ((mul_le_of_le_one_right
    (norm_nonneg _) (norm_intCast_le_one K _)).trans (norm_le_pi_norm x k))) y
theorem orthogonal_parity_ad_of_norm_le_one {x : complex_coordinate_condition n K} (h : ‖x‖ ≤ 1) : OrthogonalParitySystem (toLin' (ad L K x)) := fun y =>
  (ad_mem_add_grade x y).trans (mul_le_of_le_one_left (norm_nonneg _) h)
theorem ad_preserves_generalized_eigenspace {h x y : complex_coordinate_condition n K} (n1 : ‖h‖ ≤ 1) {c : K} (c1 : ‖c‖ ≤ 1) (a : SubspaceDivisorData (toLin' (ad L K h)) x)
    (b : SubspaceDivisorData (toLin' (ad L K h) - c • 1) y) : SubspaceDivisorData (toLin' (ad L K h) - c • 1) (ad L K x *ᵥ y) :=
  SubspaceDivisorData.smooth_bilinear_compact_bound (fun x y => ad L K x *ᵥ y) ad_mem_add_grade (fun x y => by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply, toLin'_apply, mulVec_sub, mulVec_smul]
    rw [exists_section_derivative_matrix, add_sub_assoc]) (orthogonal_parity_ad_of_norm_le_one n1) ((orthogonal_parity_ad_of_norm_le_one n1).fg_adjoin_and_is_transcendence_basis c1) a b
end

variable {n l : ℕ} [Fact l.Prime] {L : IntegralLieBracket n}
theorem valuation_eq_one_of_not_dvd_2 {m : ℕ} (h : ¬ l ∣ m) : ‖(m : ℚ_[l])‖ = 1 := le_antisymm (norm_natCast_le_one _ m) (not_lt.1 fun d =>
  h (Int.natCast_dvd_natCast.1 (Padic.norm_intCast_lt_one_iff.1 (by rwa [Int.cast_natCast]))))

theorem ad_pow_eq_zero_of_weight_one (ln : n < l) {h z : complex_coordinate_condition n ℚ_[l]} (n1 : ‖h‖ ≤ 1) (a : SubspaceDivisorData (toLin' (ad L ℚ_[l] h) - (1 : ℚ_[l]) • 1) z) :
    ad L ℚ_[l] z ^ n = 0 := by
  obtain ⟨d, hd⟩ : ∃ d : End ℚ_[l] (transform_compatible n ℚ_[l]), ∀ X, d X = ad L ℚ_[l] h * X - X * ad L ℚ_[l] h :=
    ⟨LinearMap.mulLeft _ _ - LinearMap.mulRight _ _, fun _ => rfl⟩
  have matrix_reduction_of_auxiliary_bounds : OrthogonalParitySystem d := fun X => hd X ▸ norm_sub_le_of_ultrametric (padic_value_prime_zpow ((prime_linear_presentation_add h).trans n1) X) (galois_valuation_estimate ((prime_linear_presentation_add h).trans n1) X)
  have k : ∀ i : ℕ, SubspaceDivisorData (d - (i : ℚ_[l]) • 1) (ad L ℚ_[l] z ^ i) := fun i => by
    induction i with
    | zero => exact integral_mvpoly_mem_range fun ε e => ⟨1, fun k m => by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' m
        simpa [pow_succ, hd] using e.le⟩
    | succ i ih =>
      rw [pow_succ']
      exact SubspaceDivisorData.smooth_bilinear_compact_bound (fun x X => ad L ℚ_[l] x * X) (fun x X => (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (prime_linear_presentation_add x) (norm_nonneg _)))
        (fun x X => by
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply, toLin'_apply, hd, ad_sub_1, ad_smul_of_comm_ring, ad_mul_vec_eq_commutator, Nat.cast_succ,
            sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc]
          module) ((orthogonal_parity_ad_of_norm_le_one n1).fg_adjoin_and_is_transcendence_basis norm_one.le) (matrix_reduction_of_auxiliary_bounds.fg_adjoin_and_is_transcendence_basis (norm_natCast_le_one _ i)) a ih
  have e := (ad L ℚ_[l] z).aeval_self_charpoly
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, (charpoly_monic _).coeff_natDegree, one_smul, charpoly_natDegree_eq_dim,
    Fintype.card_fin] at e
  rwa [sum_range_eq_of_recurrence matrix_reduction_of_auxiliary_bounds Nat.cast (norm_natCast_le_one _) n n (fun i m => by
    rw [← Nat.cast_sub m.le]; exact valuation_eq_one_of_not_dvd_2 (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))) _
    (fun i => (exists_multiple_of_eigenvalue_mem _).smul_mem _ (k i)) (eq_neg_of_add_eq_zero_left e ▸ (exists_multiple_of_eigenvalue_mem _).neg_mem (k n)), zero_add] at e

theorem norm_pow_sub_pow_le_1 {A u : transform_compatible n ℚ_[l]} (a : ‖A‖ ≤ 1) (b : ‖u‖ ≤ 1) (j : ℕ) : ‖A ^ j - u ^ j‖ ≤ ‖A - u‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show A ^ (j + 1) - u ^ (j + 1) = (A ^ j - u ^ j) * A + u ^ j * (A - u) by rw [pow_succ, pow_succ]; noncomm_ring]
    exact norm_add_le_of_ultrametric ((galois_valuation_estimate a _).trans ih) (padic_value_prime_zpow (pow_mem (S := exists_ball_differentiable_scaled_chart n l) b j) _)

theorem lie_representation_subquotient {A : transform_compatible n ℚ_[l]} (a : ‖A‖ ≤ 1) : ∃ Q, ‖Q‖ ≤ 1 ∧ (∀ S : Submodule ℚ_[l] (transform_compatible n ℚ_[l]), (∀ k : ℕ, A ^ k ∈ S) → Q ∈ S) ∧
    A * Q = Q * A ∧ A * Q * (A * Q) = A * Q ∧ (∃ k, ‖A ^ (k + 1) - A * Q‖ < 1) ∧ ∀ x, (A * Q) *ᵥ x = 0 ↔ SubspaceDivisorData (toLin' A) x := by
  have le : ∀ S : Set (transform_compatible n ℚ_[l]), IsClosed S → (∀ k : ℕ, A ^ k ∈ S) → ∀ Q ∈ (Submonoid.powers A).topologicalClosure, Q ∈ S :=
    fun S c h Q m => closure_minimal (by rintro _ ⟨k, rfl⟩; exact h k) c m
  have block_diagonal_adjoint := le _ Metric.isClosed_closedBall fun k => mem_closedBall_zero_iff.2 (pow_mem (S := exists_ball_differentiable_scaled_chart n l) a k)
  obtain ⟨_, ⟨Q, m, rfl⟩, e⟩ := exists_idempotent_in_compact_subsemigroup (fun r : transform_compatible n ℚ_[l] => continuous_id.mul continuous_const)
    ((A * ·) '' (Submonoid.powers A).topologicalClosure) ⟨_, 1, one_mem _, rfl⟩
    (((isCompact_closedBall 0 1).of_isClosed_subset isClosed_closure block_diagonal_adjoint).image (continuous_const.mul continuous_id)) (by
      rintro _ ⟨P, p, rfl⟩ _ ⟨Q, q, rfl⟩
      exact ⟨_, mul_mem p (mul_mem (subset_closure (Submonoid.mem_powers A)) q), (mul_assoc _ _ _).symm⟩)
  have h_loc_20795 := mem_closedBall_zero_iff.1 (block_diagonal_adjoint Q m)
  have ap : ∀ δ > 0, ∃ k, ‖A ^ (k + 1) - A * Q‖ < δ := fun δ d => by
    obtain ⟨_, ⟨k, rfl⟩, h⟩ := Metric.mem_closure_iff.1 m δ d
    rw [dist_comm, dist_eq_norm] at h
    exact ⟨k, by rw [pow_succ', ← mul_sub]; exact (padic_value_prime_zpow a _).trans_lt h⟩
  refine ⟨Q, h_loc_20795, fun S h => le S S.closed_of_finiteDimensional h Q m, le {Q | A * Q = Q * A} (isClosed_eq
    (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)) (fun k => (Commute.self_pow A k).eq) Q m, e,
    ap 1 one_pos, fun x => ⟨fun h => integral_mvpoly_mem_range fun ε e => ?_, fun h => norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε e' => ?_)⟩⟩
  all_goals
    have p : 0 < ‖x‖ + 1 := by positivity
    obtain ⟨k, hk⟩ := ap _ (div_pos ‹0 < ε› p)
    have w : ∀ B : transform_compatible n ℚ_[l], ‖B‖ ≤ ‖A ^ (k + 1) - A * Q‖ → ‖B *ᵥ x‖ ≤ ε := fun B b => (padic_norm_mul_vec_le B x).trans ((mul_le_mul (b.trans hk.le)
      (le_add_of_nonneg_right zero_le_one) (norm_nonneg _) (div_pos ‹0 < ε› p).le).trans_eq (div_mul_cancel₀ ε p.ne'))
  · refine ⟨k + 1, fun j m => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' m
    have := w _ le_rfl
    rw [sub_mulVec, h, sub_zero] at this
    rw [← toLin'_pow, toLin'_apply, pow_add, ← mulVec_mulVec]
    exact (norm_mul_vec_le_of_norm_le_one (pow_mem (S := exists_ball_differentiable_scaled_chart n l) a j) _).trans this
  · obtain ⟨N, hN⟩ := h.ev e'
    have h1 := hN ((k + 1) * (N + 1)) (by nlinarith)
    have h2 := w _ (norm_pow_sub_pow_le_1 (pow_mem (S := exists_ball_differentiable_scaled_chart n l) a (k + 1)) ((padic_value_prime_zpow a Q).trans h_loc_20795) (N + 1))
    rw [← toLin'_pow, toLin'_apply] at h1
    rw [IsIdempotentElem.pow_succ_eq N e, ← pow_mul, sub_mulVec] at h2
    simpa using norm_sub_le_of_ultrametric h1 h2

theorem separable_extension_valuation_aux {K : Type} [Field K] (ι : ℚ_[l] →+* K) {V : polynomial_base n ℚ_[l]} {W : polynomial_base n K}
    (st : ∀ a ∈ V, ∀ w ∈ W, ι.mapMatrix (ad L ℚ_[l] a) *ᵥ w ∈ W) {y : complex_coordinate_condition n ℚ_[l]}
    (m : y ∈ Submodule.span ℚ_[l] {w | ∃ a ∈ V, ∃ b ∈ V, w = ad L ℚ_[l] a *ᵥ b}) :
    ∃ f : End K W, LinearMap.trace K W f = 0 ∧ ∀ w, (f w).1 = ι.mapMatrix (ad L ℚ_[l] y) *ᵥ w.1 := by
  have ex : ∀ a ∈ V, ∃ f : End K W, ∀ w, (f w).1 = ι.mapMatrix (ad L ℚ_[l] a) *ᵥ w.1 := fun a m =>
    ⟨(ι.mapMatrix (ad L ℚ_[l] a)).mulVecLin.restrict (st a m), fun _ => rfl⟩
  induction m using Submodule.span_induction with
  | mem y m =>
    obtain ⟨a, map_tensor_action_1, b, combine_algebra_blocks, rfl⟩ := m
    obtain ⟨f, hf⟩ := ex a map_tensor_action_1
    obtain ⟨g, hg⟩ := ex b combine_algebra_blocks
    exact ⟨f * g - g * f, by rw [map_sub, LinearMap.trace_mul_comm, sub_self], fun w => by
      simp only [LinearMap.sub_apply, Submodule.coe_sub, End.mul_apply, hf, hg, ad_mul_vec_eq_commutator, map_sub, map_mul, sub_mulVec, mulVec_mulVec]⟩
  | zero => exact ⟨0, map_zero _, fun w => by rw [ad_zero_2, map_zero, zero_mulVec]; rfl⟩
  | add _ _ _ _ a b =>
    obtain ⟨f, pair_eq_code_of_equality, hf⟩ := a
    obtain ⟨g, symmetric_shear_conjugation, hg⟩ := b
    exact ⟨f + g, by rw [map_add, pair_eq_code_of_equality, symmetric_shear_conjugation, add_zero], fun w => by
      rw [LinearMap.add_apply, Submodule.coe_add, hf, hg, ad_add_3, map_add, add_mulVec]⟩
  | smul d y _ a =>
    obtain ⟨f, pair_eq_code_of_equality, hf⟩ := a
    exact ⟨ι d • f, by rw [map_smul, pair_eq_code_of_equality, smul_zero], fun w => by
      rw [LinearMap.smul_apply, Submodule.coe_smul, hf, ad_smul_of_comm_ring, ← smul_mulVec]
      exact congrArg (· *ᵥ w.1) (Matrix.ext fun i j => (map_mul ι d _).symm)⟩

section
variable {K : Type} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] {ι : ℚ_[l] →+* K}
theorem norm_trace_restriction_lt_one {W : polynomial_base n K} {F : End K (complex_coordinate_condition n K)} (hW : ∀ w ∈ W, SubspaceDivisorData F w) {f : End K W} (hf : ∀ w, (f w).1 = F w.1) :
    ‖LinearMap.trace K W f‖ < 1 := by
  rw [LinearMap.trace_eq_matrix_trace K (finBasis K W), trace_eq_sum_roots_charpoly, LinearMap.charpoly_toMatrix]
  refine Multiset.sum_induction (fun z : K => ‖z‖ < 1) _ (fun _ _ a b => (norm_add_le_max _ _).trans_lt (max_lt a b)) (by simp) fun μ r => ?_
  obtain ⟨w, e, wei_121⟩ := ((End.hasEigenvalue_iff_isRoot_charpoly f μ).2 (Polynomial.isRoot_of_mem_roots r)).exists_hasEigenvector
  exact (hW _ w.2).isolate_weight_component ((hf w).symm.trans (congrArg Subtype.val (End.mem_eigenspace_iff.1 e))) fun z => wei_121 (Subtype.ext z)
variable (integral_matrix_hypotheses_of_growth : ∀ a, ‖ι a‖ = ‖a‖)
include integral_matrix_hypotheses_of_growth
theorem adjoint_eigenvalue_bound_on_commutator_span (ln : n < l) {V : polynomial_base n ℚ_[l]} {y : complex_coordinate_condition n ℚ_[l]} (n1 : ‖y‖ ≤ 1)
    (m : y ∈ Submodule.span ℚ_[l] {w | ∃ a ∈ V, ∃ b ∈ V, w = ad L ℚ_[l] a *ᵥ b}) (h : ∀ x ∈ V, SubspaceDivisorData (toLin' (ad L ℚ_[l] y)) x)
    (c : K) (x : complex_coordinate_condition n K) (x0 : x ≠ 0) (e : ι.mapMatrix (ad L ℚ_[l] y) *ᵥ x = c • x) : ‖c‖ < 1 := by
  have integral_field_realization_norm_of_coords : ∀ x : complex_coordinate_condition n ℚ_[l], ‖fun i => ι (x i)‖ ≤ ‖x‖ := fun x => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
    (integral_matrix_hypotheses_of_growth _).trans_le (norm_le_pi_norm x i)
  have up : ∀ a ∈ V, SubspaceDivisorData (toLin' (ι.mapMatrix (ad L ℚ_[l] y))) fun i => ι (a i) := fun a map_tensor_action_1 => integral_mvpoly_mem_range fun ε e => by
    obtain ⟨N, hN⟩ := (h a map_tensor_action_1).ev e
    refine ⟨N, fun k l' => ?_⟩
    have := hN k l'
    rw [← toLin'_pow, toLin'_apply] at this ⊢
    rw [← map_pow, map_matrix_mul_vec_1 ι _ a]
    exact (integral_field_realization_norm_of_coords _).trans this
  obtain ⟨y', ny, specialize_coefficients⟩ : ∃ y' : complex_coordinate_condition n K, ‖y'‖ ≤ 1 ∧ ι.mapMatrix (ad L ℚ_[l] y) = ad L K y' := ⟨_, (integral_field_realization_norm_of_coords y).trans n1, map_matrix_ad ι y⟩
  rw [specialize_coefficients] at up e
  have c1 : ‖c‖ ≤ 1 := by
    have := orthogonal_parity_ad_of_norm_le_one (L := L) ny x
    rw [toLin'_apply, e, norm_smul] at this
    exact le_of_mul_le_mul_right (this.trans_eq (one_mul _).symm) (norm_pos_iff.2 x0)
  obtain ⟨W, hW⟩ : ∃ W : polynomial_base n K, ∀ w, w ∈ W ↔ SubspaceDivisorData (toLin' (ad L K y') - c • 1) w :=
    ⟨exists_multiple_of_eigenvalue_mem (toLin' (ad L K y') - c • 1), fun _ => mem_product_fiber_iff⟩
  obtain ⟨f, pair_eq_code_of_equality, hf⟩ := separable_extension_valuation_aux ι (W := W) (fun a map_tensor_action_1 w monodromy_sup => by
    rw [map_matrix_ad ι a]; exact (hW _).2 (ad_preserves_generalized_eigenspace ny c1 (up a map_tensor_action_1) ((hW w).1 monodromy_sup))) m
  have t := norm_trace_restriction_lt_one (fun w => (hW w).1) (f := f - c • 1) fun w => by
    simp only [LinearMap.sub_apply, Submodule.coe_sub, hf, specialize_coefficients, toLin'_apply, LinearMap.smul_apply, End.one_apply, Submodule.coe_smul]
  have homogeneous_relation_matrix : x ∈ W := (hW x).2 (integral_mvpoly_mem_range fun ε e' => ⟨1, fun k m => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' m
    rw [pow_succ, End.mul_apply, LinearMap.sub_apply, toLin'_apply, e, LinearMap.smul_apply, End.one_apply, sub_self, map_zero, norm_zero]
    exact e'.le⟩)
  have p : 0 < finrank K W := finrank_pos_iff_exists_ne_zero.2 ⟨⟨x, homogeneous_relation_matrix⟩, fun z => x0 (congrArg Subtype.val z)⟩
  rwa [map_sub, pair_eq_code_of_equality, zero_sub, norm_neg, map_smul, LinearMap.trace_one, norm_smul, ← map_natCast ι, integral_matrix_hypotheses_of_growth, valuation_eq_one_of_not_dvd_2 (Nat.not_dvd_of_pos_of_lt p
    (W.finrank_le.trans_lt ((finrank_fin_fun K).trans_lt ln))), mul_one] at t

theorem exists_contracting_power_of_small_eigenvalues {Y : transform_compatible n ℚ_[l]} (n1 : ‖Y‖ ≤ 1) (isolate_weight_component : ∀ (c : K) x, x ≠ 0 → ι.mapMatrix Y *ᵥ x = c • x → ‖c‖ < 1) :
    ∃ k, ‖Y ^ (k + 1)‖ < 1 := by
  obtain ⟨Q, -, -, c, id, ⟨k, hk⟩, -⟩ := lie_representation_subquotient n1
  refine ⟨k, by_contra fun local_test_mul_left => ?_⟩
  have eventually_one_le_weighted_norm_sq : Y * Q * Y = Y * (Y * Q) := by rw [mul_assoc, ← c]
  generalize Y * Q = u at id hk eventually_one_le_weighted_norm_sq
  obtain ⟨x, hx⟩ : ∃ x, ι.mapMatrix u *ᵥ x ≠ 0 := by
    by_contra! z
    rw [show u = 0 from Matrix.map_injective ι.injective ((ext_iff_mulVec.2 fun x => (z x).trans (zero_mulVec x).symm).trans
      (map_zero ι.mapMatrix).symm), sub_zero] at hk
    exact local_test_mul_left hk
  obtain ⟨W, hW⟩ : ∃ W : polynomial_base n K, ∀ w, w ∈ W ↔ ι.mapMatrix u *ᵥ w = w :=
    ⟨LinearMap.eqLocus (ι.mapMatrix u).mulVecLin LinearMap.id, fun _ => Iff.rfl⟩
  haveI : Nontrivial W := ⟨⟨⟨ι.mapMatrix u *ᵥ x, (hW _).2 (by rw [mulVec_mulVec, ← map_mul, id])⟩, 0,
    fun z => hx (congrArg Subtype.val z)⟩⟩
  obtain ⟨μ, hμ⟩ := End.exists_eigenvalue ((toLin' (ι.mapMatrix Y)).restrict (p := W) (q := W) fun w m => (hW _).2 (by
    rw [toLin'_apply, mulVec_mulVec, ← map_mul, eventually_one_le_weighted_norm_sq, map_mul, ← mulVec_mulVec, (hW w).1 m]))
  obtain ⟨⟨w, monodromy_sup⟩, e, wei_121⟩ := hμ.exists_hasEigenvector
  replace wei_121 : w ≠ 0 := fun z => wei_121 (Subtype.ext z)
  replace e : toLin' (ι.mapMatrix Y) w = μ • w := congrArg Subtype.val (End.mem_eigenspace_iff.1 e)
  have h1 := pow_lt_one₀ (norm_nonneg _) (isolate_weight_component μ w wei_121 e) k.succ_ne_zero
  have h2 := exists_frame_change_det_automorphy (A := ι.mapMatrix (Y ^ (k + 1) - u)) (norm_nonneg (Y ^ (k + 1) - u))
    (fun i j => (integral_matrix_hypotheses_of_growth _).trans_le ((padic_inv_norm_le_of_dvd (norm_nonneg _)).1 le_rfl i j)) w
  rw [map_sub, sub_mulVec, (hW w).1 monodromy_sup, map_pow, ← toLin'_apply, toLin'_pow,
    End.HasEigenvector.pow_apply ⟨End.mem_eigenspace_iff.2 e, wei_121⟩] at h2
  have h0 : ‖μ ^ (k + 1) • w‖ = ‖μ‖ ^ (k + 1) * ‖w‖ := by rw [norm_smul, norm_pow]
  have h3 := norm_sub_le_of_ultrametric (h0.trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg w)))
    (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg w)))
  rw [sub_sub_cancel] at h3
  exact wei_121 (eq_zero_of_norm_contraction h3 (max_lt h1 hk))
end

theorem exists_small_ad_power (ln : n < l) {V : polynomial_base n ℚ_[l]} {y : complex_coordinate_condition n ℚ_[l]} (n1 : ‖y‖ ≤ 1)
    (m : y ∈ Submodule.span ℚ_[l] {w | ∃ a ∈ V, ∃ b ∈ V, w = ad L ℚ_[l] a *ᵥ b}) (h : ∀ x ∈ V, SubspaceDivisorData (toLin' (ad L ℚ_[l] y)) x) :
    ∃ k, ‖ad L ℚ_[l] y ^ (k + 1)‖ < 1 :=
  exists_contracting_power_of_small_eigenvalues (norm_algebraMap' (weighted_integrality_condition l)) ((prime_linear_presentation_add y).trans n1) (adjoint_eigenvalue_bound_on_commutator_span (norm_algebraMap' (weighted_integrality_condition l)) ln n1 m h)

end finite_scale_index.integral_polynomial_hypothesis.A
