module
public import P.SmallRangeSequence_M63347
import P.IntegralBlockFormInjective_M84051
import P.TranscendentalSecondCoordinate_M78494
import P.EventuallyLambdaPos_M94976

@[expose] public section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.PrimeResidues_6
open number_field_zeta_condition MetricCone

theorem weight_integral_eq_double_sum (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) : number_field_zeta_condition.paired_integrals_eq_diagonal n κ a = number_field_zeta_condition.paired_integrals_eq_diagonal n 1 a * κ := by
  simp [number_field_zeta_condition.paired_integrals_eq_diagonal, Finset.sum_mul]

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem norm_sq_eq_gram_sum {ζ : IndependentSum W n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : IndependentSumAdditivity ζ κ κ₁ l) {E : σ → characteristic_locus → ZMod (p ^ n)}
    (hE : siegel_uniformization_1 fun ω α => E α ω) (a : σ × Fin n → ℝ≥0) :
    isi_100 (ζ E a) ^ 2 = (∑ x, ∑ y, (a x : ℝ) * sum_100 σ n 1 x y * a y) * κ := by
  rw [← MetricCone.pairing_self_eq_norm_sq, h.gram E a a hE, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [sum_100]
  split_ifs <;> ring

theorem uniform_approximation_bound {ζ ζ' : IndependentSum W n} {κ κ' e δ r : ℝ} {α γ : σ} (eva_108 : α ≠ γ) {a : σ × Fin n → ℝ≥0} {k : ℕ}
    (mab_100 : ∀ E : σ → characteristic_locus → ZMod (p ^ n), (siegel_uniformization_1 fun ω α => E α ω) → dist (ζ' E a) (ζ E a) ≤ δ)
    (size : ∀ E : σ → characteristic_locus → ZMod (p ^ n), (siegel_uniformization_1 fun ω α => E α ω) → isi_100 (ζ E a) ≤ r)
    (h : independent_sum_pair_condition ζ κ α γ a k e) :
    independent_sum_pair_condition ζ' κ' α γ a k (e + (number_field_zeta_condition.paired_integrals_eq_diagonal n 1 (fun j => a (α, j)) - number_field_zeta_condition.paired_integrals_eq_diagonal n 1 fun j => a (γ, j)) * (κ - κ') +
      2 * k * (δ * (2 * r + δ))) := by
  intro E N β χ s hE hN hβ hs
  have key := h E N β χ s hE hN hβ hs
  beta_reduce at key ⊢
  have h_loc_24243 : ∀ v, siegel_uniformization_1 fun ω δ => Function.update E α (fun ω => E α ω + N v * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using ResidueIntegration_1.siegel_uniformization_unit_shear hE eva_108 isUnit_one (N v)
  have h_mem_2178 := ResidueIntegration_1.siegel_uniformization_unit_shear hE eva_108 hβ χ
  have hinj : Function.Injective fun v => residue_point_over_closure (reduce_mod_prime (N v)) := fun v w hvw => hN (by
    simpa [residue_point_over_closure, (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective.eq_iff] using hvw)
  set z := fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a
  set z' := fun v => ζ' (Function.update E α fun ω => E α ω + N v * E γ ω) a
  set y := ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  set y' := ζ' (Function.update E α fun ω => β * E α ω + χ * E γ ω) a
  have hδ : 0 ≤ δ := dist_nonneg.trans (mab_100 E hE)
  have exists_uniform_weight_power_bound : ∀ {x x' : W.M.F}, dist x' x ≤ δ → MetricCone.isi_100 x ≤ r → MetricCone.isi_100 x' ≤ r + δ := fun {x x'} hd hx =>
    show dist x' 0 ≤ r + δ from ((dist_triangle x' x 0).trans (add_le_add hd hx)).trans_eq (add_comm _ _)
  obtain ⟨hd, -⟩ := interpolate_dist_and_size_le W.mass p hinj z z' (residue_point_over_closure s)
  obtain ⟨-, hn⟩ := interpolate_dist_and_size_le W.mass p hinj z' z (residue_point_over_closure s)
  have hd' : dist (perfect_field_interpolant p (fun v => residue_point_over_closure (reduce_mod_prime (N v))) z (residue_point_over_closure s)) (perfect_field_interpolant p (fun v => residue_point_over_closure (reduce_mod_prime (N v))) z' (residue_point_over_closure s)) ≤ k * δ :=
    hd.trans ((Finset.sum_le_sum fun v _ => (dist_comm (z v) (z' v)).le.trans (mab_100 _ (h_loc_24243 v))).trans_eq (by simp))
  have hn' : MetricCone.isi_100 (perfect_field_interpolant p (fun v => residue_point_over_closure (reduce_mod_prime (N v))) z' (residue_point_over_closure s)) ≤ k * (r + δ) :=
    hn.trans ((Finset.sum_le_sum fun v _ => exists_uniform_weight_power_bound (mab_100 _ (h_loc_24243 v)) (size _ (h_loc_24243 v))).trans_eq (by simp [mul_add]))
  have q₁ := MetricCone.pairing_mixed_sub_le (perfect_field_interpolant p (fun v => residue_point_over_closure (reduce_mod_prime (N v))) z (residue_point_over_closure s)) (perfect_field_interpolant p (fun v => residue_point_over_closure (reduce_mod_prime (N v))) z' (residue_point_over_closure s)) y 0
  have q₂ := MetricCone.pairing_mixed_sub_le (perfect_field_interpolant p (fun v => residue_point_over_closure (reduce_mod_prime (N v))) z' (residue_point_over_closure s)) 0 y y'
  simp only [MetricCone.bilinear_form_zero_right, MetricCone.bilinear_form_zero_left, sub_zero, add_zero] at q₁ q₂
  change _ ≤ _ * MetricCone.isi_100 y at q₁
  change _ ≤ MetricCone.isi_100 _ * _ at q₂
  have hy : MetricCone.isi_100 y ≤ r := size _ h_mem_2178
  have h_loc_7969 : dist y y' ≤ δ := (dist_comm y y').le.trans (mab_100 _ h_mem_2178)
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hr : 0 ≤ r := (MetricCone.matrix_norm_nonneg _).trans hy
  have m₁ := mul_le_mul hd' hy (MetricCone.matrix_norm_nonneg _) (mul_nonneg hk hδ)
  have m₂ := mul_le_mul hn' h_loc_7969 dist_nonneg (mul_nonneg hk (by linarith))
  have u := size E hE
  have u' := exists_uniform_weight_power_bound (mab_100 E hE) u
  have eva_110 : |MetricCone.isi_100 (ζ' E a) - MetricCone.isi_100 (ζ E a)| ≤ δ := (abs_dist_sub_le _ _ 0).trans (mab_100 E hE)
  rw [abs_le] at eva_110
  have sq : MetricCone.isi_100 (ζ' E a) ^ 2 - MetricCone.isi_100 (ζ E a) ^ 2 ≤ δ * (2 * r + δ) := by
    nlinarith [MetricCone.matrix_norm_nonneg (ζ E a), MetricCone.matrix_norm_nonneg (ζ' E a)]
  have h_loc_17184 := mul_le_mul_of_nonneg_left sq hk
  rw [weight_integral_eq_double_sum n κ, weight_integral_eq_double_sum n κ] at key
  rw [weight_integral_eq_double_sum n κ', weight_integral_eq_double_sum n κ']
  linarith

private theorem independent_sum_pair_condition_mono {ζ : IndependentSum W n} {κ : ℝ} {α γ : σ} {a : σ × Fin n → ℝ≥0} {k : ℕ} {e e' : ℝ}
    (h : independent_sum_pair_condition ζ κ α γ a k e) (he : e ≤ e') : independent_sum_pair_condition ζ κ α γ a k e' :=
  fun E N β χ s h₁ h₂ h₃ h₄ => le_trans (by linarith) (h E N β χ s h₁ h₂ h₃ h₄)
end Prime

variable {R : UltrafilterScale} (S : ResidueDerivationData R) {ζ : ∀ p : ℕ × Nat.Primes, IndependentSum (p := p.2) (S.A.res p.2) R.n}

abbrev prime_independent_family (ζ : ∀ p : ℕ × Nat.Primes, IndependentSum (p := p.2) (S.A.res p.2) R.n) : Prop :=
  ∀ ε > 0, ∀ᶠ p in R.prime_scale_filter, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    (E : σ → characteristic_locus → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), siegel_uniformization_1 (fun ω α => E α ω) →
    dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1

theorem uniform_norm_le_scale {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ × Fin R.n → ℝ≥0) : ∃ c : ℝ, ∀ᶠ p in R.prime_scale_filter,
    ∀ E : σ → characteristic_locus → ZMod ((p.2 : ℕ) ^ R.n), (siegel_uniformization_1 fun ω α => E α ω) → isi_100 (S.ζ p E a) ≤ c * S.lam p.1 := by
  have hk : ∀ᶠ p in R.prime_scale_filter, 0 < S.valuation_specialization_of_integral_generator p.1 ∧ S.valuation_specialization_of_integral_generator p.1 ≤ (S.κ + 1) * (S.lam p.1 : ℝ) ^ 2 := by
    filter_upwards [(S.limit_value.comp R.tendsto_fst_ultrafilter).eventually (Ioo_mem_nhds S.quadratic_bound (lt_add_one S.κ)),
      PrimeResidueDistribution.eventually_lambda_pos (S := S)] with p hp hl
    have e : S.valuation_specialization_of_integral_generator p.1 = S.valuation_specialization_of_integral_generator p.1 / (S.lam p.1 : ℝ) ^ 2 * (S.lam p.1 : ℝ) ^ 2 := (div_mul_cancel₀ _ (by positivity)).symm
    rw [e]
    exact ⟨mul_pos hp.1 (by positivity), mul_le_mul_of_nonneg_right hp.2.le (by positivity)⟩
  obtain ⟨G, hG⟩ : ∃ G, ∑ x, ∑ y, (a x : ℝ) * sum_100 σ R.n 1 x y * a y = G := ⟨_, rfl⟩
  refine ⟨√(max G 0 * (S.κ + 1)), ?_⟩
  filter_upwards [S.moment_bounds_of_normalization, hk, PrimeResidueDistribution.eventually_lambda_pos (S := S)] with p hz hkp hl E hE
  have hsq : MetricCone.isi_100 (S.ζ p E a) ^ 2 ≤ max G 0 * (S.κ + 1) * (S.lam p.1 : ℝ) ^ 2 := by
    rw [norm_sq_eq_gram_sum hz hE a, hG, mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_max_left G 0) hkp.1.le).trans
      (mul_le_mul_of_nonneg_left hkp.2 (le_max_right G 0))
  calc MetricCone.isi_100 (S.ζ p E a) = √(MetricCone.isi_100 (S.ζ p E a) ^ 2) := (Real.sqrt_sq (MetricCone.matrix_norm_nonneg _)).symm
    _ ≤ √(max G 0 * (S.κ + 1) * (S.lam p.1 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = _ := by rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hl.le]

variable {S}

theorem prime_scale_weight_estimate {valuation_specialization_of_integral_generator : ℕ → ℝ} (lim : Tendsto (fun i => valuation_specialization_of_integral_generator i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (mab_100 : prime_independent_family S ζ) {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n → ℝ≥0} (k : ℕ) {ε : ℝ}
    (eva_108 : α ≠ γ) (ha : weight_vector_condition (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) :
    ∀ᶠ p in R.prime_scale_filter, independent_sum_pair_condition (ζ p) (valuation_specialization_of_integral_generator p.1) α γ a k (ε * (S.lam p.1 : ℝ) ^ 2) := by
  obtain ⟨c, hc⟩ := uniform_norm_le_scale S a
  obtain ⟨uniform_bound_self_adjoint_integral_matrix, hsa⟩ : ∃ uniform_bound_self_adjoint_integral_matrix, ∑ q, (a q : ℝ) = uniform_bound_self_adjoint_integral_matrix := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, (number_field_zeta_condition.paired_integrals_eq_diagonal R.n 1 fun j => a (α, j)) - number_field_zeta_condition.paired_integrals_eq_diagonal R.n 1 (fun j => a (γ, j)) = D :=
    ⟨_, rfl⟩
  have h_le_458 : 0 ≤ uniform_bound_self_adjoint_integral_matrix := hsa ▸ Finset.sum_nonneg fun q _ => (a q).2
  obtain ⟨M, hM⟩ : ∃ M, 2 * k * uniform_bound_self_adjoint_integral_matrix * (2 * |c| + uniform_bound_self_adjoint_integral_matrix) + 1 = M := ⟨_, rfl⟩
  have M0 : 0 < M := hM ▸ by positivity
  obtain ⟨η, hη⟩ : ∃ η, min 1 (ε / (4 * M)) = η := ⟨_, rfl⟩
  have eta_pos : 0 < η := hη ▸ lt_min one_pos (by positivity)
  have h_le_2666 : η ≤ 1 := hη ▸ min_le_left _ _
  have h_le_7778 : η * M ≤ ε / 4 := by
    have h := hη ▸ min_le_right 1 (ε / (4 * M))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hdiff := (((S.limit_value.sub lim).const_mul D).comp R.tendsto_fst_ultrafilter).eventually
    (gt_mem_nhds (show D * (S.κ - S.κ) < ε / 4 by rw [sub_self, mul_zero]; positivity))
  filter_upwards [S.stable_lift_of_fibre_and_high α γ a k (ε / 2) eva_108 ha (by positivity), mab_100 η eta_pos, hc, PrimeResidueDistribution.eventually_lambda_pos (S := S),
    hdiff] with p hcb h_loc_19040 hcp hl hs
  have size : ∀ E : σ → characteristic_locus → ZMod ((p.2 : ℕ) ^ R.n), (siegel_uniformization_1 fun ω α => E α ω) →
      MetricCone.isi_100 (S.ζ p E a) ≤ |c| * S.lam p.1 :=
    fun E hE => (hcp E hE).trans (mul_le_mul_of_nonneg_right (le_abs_self c) hl.le)
  refine independent_sum_pair_condition_mono (uniform_approximation_bound eva_108 (fun E hE => h_loc_19040 E a hE) size hcb) ?_
  rw [hsa, hD]
  set l : ℝ := (S.lam p.1 : ℝ)
  have e₁ : D * (S.valuation_specialization_of_integral_generator p.1 - valuation_specialization_of_integral_generator p.1) = D * (S.valuation_specialization_of_integral_generator p.1 / l ^ 2 - valuation_specialization_of_integral_generator p.1 / l ^ 2) * l ^ 2 := by
    field_simp
  have m₁ : D * (S.valuation_specialization_of_integral_generator p.1 - valuation_specialization_of_integral_generator p.1) ≤ ε / 4 * l ^ 2 := e₁ ▸ mul_le_mul_of_nonneg_right hs.le (by positivity)
  have com_109 : (0 : ℝ) ≤ k := k.cast_nonneg
  have m₂ : 2 * k * uniform_bound_self_adjoint_integral_matrix * (2 * |c| + η * uniform_bound_self_adjoint_integral_matrix) ≤ M := by
    have : η * uniform_bound_self_adjoint_integral_matrix ≤ uniform_bound_self_adjoint_integral_matrix := mul_le_of_le_one_left h_le_458 h_le_2666
    have : 0 ≤ 2 * k * uniform_bound_self_adjoint_integral_matrix := by positivity
    nlinarith
  have m₃ : 2 * k * (η * uniform_bound_self_adjoint_integral_matrix * l * (2 * (|c| * l) + η * uniform_bound_self_adjoint_integral_matrix * l)) ≤ ε / 4 * l ^ 2 :=
    calc _ = η * (2 * k * uniform_bound_self_adjoint_integral_matrix * (2 * |c| + η * uniform_bound_self_adjoint_integral_matrix)) * l ^ 2 := by ring
      _ ≤ η * M * l ^ 2 := by gcongr
      _ ≤ ε / 4 * l ^ 2 := by gcongr
  linarith

theorem single_coordinate_dist_limit (mab_100 : prime_independent_family S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → characteristic_locus → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.prime_scale_filter, siegel_uniformization_1 fun ω α => E p α ω) (j : Fin R.n) :
    (fun p => dist (ζ p (E p) (Pi.single ((), j) 1)) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.prime_scale_filter]
      fun p => (S.lam p.1 : ℝ) := by
  refine IsLittleO.of_bound fun ⦃c⦄ hc => ?_
  filter_upwards [mab_100 c hc, hE] with p hp h_loc_16582
  have h := hp (E p) (Pi.single ((), j) 1) h_loc_16582
  have one : ∑ q, ((Pi.single (M := fun _ => ℝ≥0) ((), j) 1 q : ℝ≥0) : ℝ) = 1 := by
    simp [Pi.single_apply, apply_ite (fun x : ℝ≥0 => (x : ℝ))]
  rw [one, mul_one] at h
  rwa [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg _)]

theorem residue_character_reduction (mab_100 : prime_independent_family S ζ) {E : ∀ p : ℕ × Nat.Primes, Unit → characteristic_locus → ZMod ((p.2 : ℕ) ^ R.n)}
    (hE : ∀ᶠ p in R.prime_scale_filter, siegel_uniformization_1 fun ω α => E p α ω) {j : Fin R.n} {w : ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F}
    (red : (fun p => dist (w p) (S.ζ p (E p) (Pi.single ((), j) 1))) =o[R.prime_scale_filter] fun p => (S.lam p.1 : ℝ)) :
    (fun p => dist (w p) (ζ p (E p) (Pi.single ((), j) 1))) =o[R.prime_scale_filter] fun p => (S.lam p.1 : ℝ) := by
  refine (IsBigO.of_bound 1 (Eventually.of_forall fun p => ?_)).trans_isLittleO (red.add (single_coordinate_dist_limit mab_100 hE j))
  rw [one_mul, Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
  exact dist_triangle_right _ _ _

end Ari_102.Pri_101.PrimeResidues_6
