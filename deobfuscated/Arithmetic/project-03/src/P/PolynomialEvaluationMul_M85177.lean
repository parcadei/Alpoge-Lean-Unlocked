module
public import P.PeriodNeighborhood_M54826
import P.DifferentiableThetaValue_M59562
import P.DifferentiableThetaDirectionalDerivati_M09948
import P.ThetaValueQuasiPeriodic_M59580
import P.PolynomialEvaluationMul_M23442

public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MeasureTheory MvPolynomial ComplexDifferentialRank Filter Topology LatticeSeries
  ContinuousIntegration_1 NumberFieldTower_2

section Realize

variable {g M : ℕ} {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F} {s : L →+* ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {σ : Der_100 g M ≃ Der_100 g M}
  {ε : Der_100 g M → ℂ}

private theorem eval_hom_derivation_rank_polynomial (P : MvPolynomial (Der_100 g M) L)
    (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
      (fun c z => ε c * the_102 M τ z (σ c)) P z = twisted_theta_evaluation s τ σ ε P z := by
  have h2 := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) (fun c z => ε c * the_102 M τ z (σ c)) P
  have h3 : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) = s := RingHom.ext fun _ => rfl
  rw [h3] at h2
  exact h2

private theorem polynomial_evaluation_mul (P Q : MvPolynomial (Der_100 g M) L)
    (z : Fin g → ℂ) :
    twisted_theta_evaluation s τ σ ε (P * Q) z =
      twisted_theta_evaluation s τ σ ε P z * twisted_theta_evaluation s τ σ ε Q z := by
  simp [twisted_theta_evaluation, MvPolynomial.eval₂_mul]

private theorem twisted_theta_add (P Q : MvPolynomial (Der_100 g M) L)
    (z : Fin g → ℂ) :
    twisted_theta_evaluation s τ σ ε (P + Q) z =
      twisted_theta_evaluation s τ σ ε P z + twisted_theta_evaluation s τ σ ε Q z := by
  simp [twisted_theta_evaluation, MvPolynomial.eval₂_add]

private theorem twisted_theta_eq_zero
    (exists_det_difference_representation : RingHom.ker ρ = twisted_theta_relation_ideal L s τ M σ ε)
    {P : MvPolynomial (Der_100 g M) L} (h : ρ P = 0) (z : Fin g → ℂ) :
    twisted_theta_evaluation s τ σ ε P z = 0 := by
  have hP : P ∈ twisted_theta_relation_ideal L s τ M σ ε := by
    rw [← exists_det_difference_representation]
    exact h
  have h1 := congrFun (RingHom.mem_ker.1 hP) z
  rw [← eval_hom_derivation_rank_polynomial]
  exact h1

private theorem differentiable_theta_polynomial (hτ : Siegel_1 τ)
    (P : MvPolynomial (Der_100 g M) L) :
    Differentiable ℂ (twisted_theta_evaluation s τ σ ε P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : twisted_theta_evaluation s τ σ ε (MvPolynomial.C a) = fun _ => s a :=
      funext fun z => by simp [twisted_theta_evaluation]
    rw [this]
    exact differentiable_const _
  | add p q hp hq =>
    have : twisted_theta_evaluation s τ σ ε (p + q) =
        fun z => twisted_theta_evaluation s τ σ ε p z + twisted_theta_evaluation s τ σ ε q z :=
      funext fun z => twisted_theta_add p q z
    rw [this]
    exact hp.add hq
  | mul_X p c hp =>
    have : twisted_theta_evaluation s τ σ ε (p * MvPolynomial.X c) =
        fun z => twisted_theta_evaluation s τ σ ε p z * (ε c * the_102 M τ z (σ c)) := by
      funext z
      rw [polynomial_evaluation_mul]
      simp [twisted_theta_evaluation]
    rw [this]
    exact hp.mul ((differentiable_const _).mul (differentiable_theta_value hτ.2 (σ c)))

private theorem differentiable_twisted_theta_fderiv (hτ : Siegel_1 τ)
    (P : MvPolynomial (Der_100 g M) L) (v : Fin g → ℂ) :
    Differentiable ℂ fun z => fderiv ℂ (twisted_theta_evaluation s τ σ ε P) z v := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : twisted_theta_evaluation s τ σ ε (MvPolynomial.C a) = fun _ => s a :=
      funext fun z => by simp [twisted_theta_evaluation]
    have h0 : (fun z => fderiv ℂ (fun _ : Fin g → ℂ => s a) z v) = fun _ => 0 :=
      funext fun z => by simp
    rw [this, h0]
    exact differentiable_const _
  | add p q hp hq =>
    have : twisted_theta_evaluation s τ σ ε (p + q) =
        fun z => twisted_theta_evaluation s τ σ ε p z + twisted_theta_evaluation s τ σ ε q z :=
      funext fun z => twisted_theta_add p q z
    have e : (fun z => fderiv ℂ (twisted_theta_evaluation s τ σ ε (p + q)) z v) = fun z =>
        fderiv ℂ (twisted_theta_evaluation s τ σ ε p) z v +
          fderiv ℂ (twisted_theta_evaluation s τ σ ε q) z v := by
      funext z
      rw [this, fderiv_fun_add (differentiable_theta_polynomial hτ p z)
        (differentiable_theta_polynomial hτ q z)]
      rfl
    rw [e]
    exact hp.add hq
  | mul_X p c hp =>
    have hθ : Differentiable ℂ fun z => the_102 M τ z (σ c) :=
      differentiable_theta_value hτ.2 (σ c)
    have hh : Differentiable ℂ fun z => ε c * the_102 M τ z (σ c) :=
      (differentiable_const _).mul hθ
    have : twisted_theta_evaluation s τ σ ε (p * MvPolynomial.X c) =
        fun z => twisted_theta_evaluation s τ σ ε p z * (ε c * the_102 M τ z (σ c)) := by
      funext z
      rw [polynomial_evaluation_mul]
      simp [twisted_theta_evaluation]
    have e : (fun z => fderiv ℂ (twisted_theta_evaluation s τ σ ε (p * MvPolynomial.X c)) z v) =
        fun z => twisted_theta_evaluation s τ σ ε p z *
            (ε c * fderiv ℂ (fun w => the_102 M τ w (σ c)) z v) +
          ε c * the_102 M τ z (σ c) * fderiv ℂ (twisted_theta_evaluation s τ σ ε p) z v := by
      funext z
      rw [this, fderiv_fun_mul (differentiable_theta_polynomial hτ p z) (hh z),
        fderiv_const_mul (hθ z)]
      simp
    rw [e]
    exact ((differentiable_theta_polynomial hτ p).mul
      ((differentiable_const _).mul (differentiable_theta_directional_derivative hτ.2 (σ c) v))).add
      (hh.mul hp)

private theorem exists_twisted_theta_evaluation_ne_zero
    (exists_det_difference_representation : RingHom.ker ρ = twisted_theta_relation_ideal L s τ M σ ε)
    {P : MvPolynomial (Der_100 g M) L} (h : ρ P ≠ 0) :
    ∃ z, twisted_theta_evaluation s τ σ ε P z ≠ 0 := by
  by_contra szp_100
  push Not at szp_100
  apply h
  have hP : P ∈ twisted_theta_relation_ideal L s τ M σ ε := by
    rw [twisted_theta_relation_ideal, RingHom.mem_ker]
    funext z
    rw [eval_hom_derivation_rank_polynomial]
    exact szp_100 z
  rw [← exists_det_difference_representation] at hP
  exact hP

private theorem siegel_chart_of_local_analytic_data (hτ : Siegel_1 τ)
    (exists_det_difference_representation : RingHom.ker ρ = twisted_theta_relation_ideal L s τ M σ ε)
    {P : MvPolynomial (Der_100 g M) L} (h : ρ P ≠ 0) :
    ∀ᵐ z, twisted_theta_evaluation s τ σ ε P z ≠ 0 :=
  ae_ne_zero_of_differentiable_1 (differentiable_theta_polynomial hτ P)
    (exists_twisted_theta_evaluation_ne_zero exists_det_difference_representation h)

private theorem twisted_theta_eval_congr
    (exists_det_difference_representation : RingHom.ker ρ = twisted_theta_relation_ideal L s τ M σ ε)
    {P Q : MvPolynomial (Der_100 g M) L} (h : ρ P = ρ Q) (z : Fin g → ℂ) :
    twisted_theta_evaluation s τ σ ε P z = twisted_theta_evaluation s τ σ ε Q z := by
  have h0 : ρ (P - Q) = 0 := by rw [map_sub, h, sub_self]
  have h1 := twisted_theta_eq_zero exists_det_difference_representation h0 z
  simp only [twisted_theta_evaluation, MvPolynomial.eval₂_sub] at h1 ⊢
  exact sub_eq_zero.1 h1

variable (s τ σ ε) in
private def derivation_degree_condition (d : ℕ) (P : MvPolynomial (Der_100 g M) L) : Prop :=
  ∀ z w : Fin g → ℂ, ∀ E : ℂ, (∀ c, the_102 M τ w c = E * the_102 M τ z c) →
    twisted_theta_evaluation s τ σ ε P w = E ^ d * twisted_theta_evaluation s τ σ ε P z

private theorem polynomial_condition_const_1 (a : L) : derivation_degree_condition s τ σ ε 0 (MvPolynomial.C a) :=
  fun z w E _ => by simp [twisted_theta_evaluation]

private theorem constant_one_satisfies_condition : derivation_degree_condition s τ σ ε 0 (1 : MvPolynomial _ L) :=
  fun z w E _ => by simp [twisted_theta_evaluation]

private theorem twisted_homogeneous_zero (d : ℕ) :
    derivation_degree_condition s τ σ ε d (0 : MvPolynomial (Der_100 g M) L) :=
  fun z w E _ => by simp [twisted_theta_evaluation]

private theorem twisted_homogeneous_variable (c : Der_100 g M) :
    derivation_degree_condition s τ σ ε 1 (MvPolynomial.X c : MvPolynomial _ L) :=
  fun z w E hE => by simp only [twisted_theta_evaluation, eval₂_X, hE]; ring

private theorem derivation_degree_condition.mul {d d' : ℕ} {P P' : MvPolynomial (Der_100 g M) L}
    (h : derivation_degree_condition s τ σ ε d P) (h' : derivation_degree_condition s τ σ ε d' P') :
    derivation_degree_condition s τ σ ε (d + d') (P * P') := fun z w E hE => by
  rw [polynomial_evaluation_mul, polynomial_evaluation_mul, h z w E hE, h' z w E hE]
  ring

private theorem derivation_degree_condition.add {d : ℕ} {P P' : MvPolynomial (Der_100 g M) L}
    (h : derivation_degree_condition s τ σ ε d P) (h' : derivation_degree_condition s τ σ ε d P') :
    derivation_degree_condition s τ σ ε d (P + P') := fun z w E hE => by
  rw [twisted_theta_add, twisted_theta_add, h z w E hE, h' z w E hE]
  ring

private theorem exists_homogeneous_fraction (hM : 0 < M) (k : evaluation_field hM ρ) :
    ∃ (A B : MvPolynomial (Der_100 g M) L) (d : ℕ), ρ B ≠ 0 ∧ (k : F) = ρ A / ρ B ∧
      derivation_degree_condition s τ σ ε d A ∧ derivation_degree_condition s τ σ ε d B := by
  obtain ⟨k, hk⟩ := k
  simp only
  induction hk using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    by_cases h0 : ρ (MvPolynomial.X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0
    · exact ⟨0, 1, 0, by simp, by simp [h0], twisted_homogeneous_zero 0, constant_one_satisfies_condition⟩
    · exact ⟨MvPolynomial.X c, _, 1, h0, rfl, twisted_homogeneous_variable c, twisted_homogeneous_variable _⟩
  | algebraMap x =>
    exact ⟨MvPolynomial.C x, 1, 0, by simp, by simp, polynomial_condition_const_1 x, constant_one_satisfies_condition⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, Q, d, hQ, rfl, hP1, h_loc_3705⟩ := hx
    obtain ⟨P', Q', d', hQ', rfl, hP2, h_le_3344⟩ := hy
    refine ⟨P * Q' + P' * Q, Q * Q', d + d', by simp [hQ, hQ'], by
      rw [div_add_div _ _ hQ hQ']; simp only [map_add, map_mul]; ring, ?_, h_loc_3705.mul h_le_3344⟩
    refine (hP1.mul h_le_3344).add ?_
    rw [add_comm]
    exact hP2.mul h_loc_3705
  | inv x _ hx =>
    obtain ⟨P, Q, d, hQ, rfl, hP1, h_loc_3705⟩ := hx
    by_cases hP : ρ P = 0
    · exact ⟨0, 1, 0, by simp, by simp [hP], twisted_homogeneous_zero 0, constant_one_satisfies_condition⟩
    · exact ⟨Q, P, d, hP, by rw [inv_div], h_loc_3705, hP1⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, Q, d, hQ, rfl, hP1, h_loc_3705⟩ := hx
    obtain ⟨P', Q', d', hQ', rfl, hP2, h_le_3344⟩ := hy
    exact ⟨P * P', Q * Q', d + d', by simp [hQ, hQ'], by rw [map_mul, map_mul, mul_div_mul_comm],
      hP1.mul hP2, h_loc_3705.mul h_le_3344⟩

private theorem twisted_period_eval_div (hM : 0 < M) (k : evaluation_field hM ρ) :
    ∃ A B : MvPolynomial (Der_100 g M) L, ρ B ≠ 0 ∧ (k : F) = ρ A / ρ B ∧
      twisted_period_evaluation s τ σ ε ρ (k : F) =
        fun z => twisted_theta_evaluation s τ σ ε A z / twisted_theta_evaluation s τ σ ε B z := by
  obtain ⟨P, Q, _, hQ, hk, -, -⟩ := exists_homogeneous_fraction (s := s) (τ := τ) (σ := σ) (ε := ε) hM k
  have hex : ∃ PQ : MvPolynomial (Der_100 g M) L × MvPolynomial (Der_100 g M) L,
      ρ PQ.2 ≠ 0 ∧ (k : F) = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, hk⟩
  refine ⟨hex.choose.1, hex.choose.2, hex.choose_spec.1, hex.choose_spec.2, ?_⟩
  funext z
  rw [twisted_period_evaluation, dite_eq_left_of_eq_true (eq_true hex)]

private theorem eventually_periodic_twisted_eval (hM : 0 < M) (hτ : Siegel_1 τ)
    (exists_det_difference_representation : RingHom.ker ρ = twisted_theta_relation_ideal L s τ M σ ε) (k : evaluation_field hM ρ)
    (p q : Fin g → ℤ) :
    ∀ᵐ z, (fun w => twisted_period_evaluation s τ σ ε ρ (k : F) (w + period_lattice_vector_3 τ M p q)) =ᶠ[𝓝 z]
      twisted_period_evaluation s τ σ ε ρ (k : F) := by
  obtain ⟨P, Q, hQ, hk, h_loc_24996⟩ :=
    twisted_period_eval_div (s := s) (τ := τ) (σ := σ) (ε := ε) hM k
  obtain ⟨A, B, d, hB, hk', hA, hBs⟩ :=
    exists_homogeneous_fraction (s := s) (τ := τ) (σ := σ) (ε := ε) hM k
  set v := period_lattice_vector_3 τ M p q
  have h_loc_4251 : ∀ w, twisted_theta_evaluation s τ σ ε P w * twisted_theta_evaluation s τ σ ε B w =
      twisted_theta_evaluation s τ σ ε A w * twisted_theta_evaluation s τ σ ε Q w := by
    intro w
    have h1 : ρ (P * B) = ρ (A * Q) := by
      rw [map_mul, map_mul]
      exact (div_eq_div_iff hQ hB).1 (hk.symm.trans hk')
    have h2 := twisted_theta_eval_congr exists_det_difference_representation h1 w
    rwa [polynomial_evaluation_mul, polynomial_evaluation_mul] at h2
  have h_loc_7783 := differentiable_theta_polynomial (s := s) (σ := σ) (ε := ε) hτ Q
  have h_le_2249 := differentiable_theta_polynomial (s := s) (σ := σ) (ε := ε) hτ B
  have h_diff_19 : Differentiable ℂ (twisted_theta_evaluation s τ σ ε Q ∘ fun z => z + v) :=
    h_loc_7783.comp (differentiable_id.add_const v)
  have h_loc_18077 : ∀ᵐ z, twisted_theta_evaluation s τ σ ε Q (z + v) ≠ 0 := by
    refine ae_ne_zero_of_differentiable_1 h_diff_19 ?_
    obtain ⟨z, hz⟩ := exists_twisted_theta_evaluation_ne_zero exists_det_difference_representation hQ
    exact ⟨z - v, by simpa using hz⟩
  filter_upwards [siegel_chart_of_local_analytic_data hτ exists_det_difference_representation hQ, h_loc_18077,
    siegel_chart_of_local_analytic_data hτ exists_det_difference_representation hB] with z coordinate_height_bound_one hz2 hz3
  have hU : IsOpen ({w | twisted_theta_evaluation s τ σ ε Q w ≠ 0} ∩
      ({w | twisted_theta_evaluation s τ σ ε Q (w + v) ≠ 0} ∩ {w | twisted_theta_evaluation s τ σ ε B w ≠ 0})) :=
    (isOpen_ne_fun h_loc_7783.continuous continuous_const).inter
      ((isOpen_ne_fun h_diff_19.continuous continuous_const).inter
        (isOpen_ne_fun h_le_2249.continuous continuous_const))
  filter_upwards [hU.mem_nhds ⟨coordinate_height_bound_one, hz2, hz3⟩] with w hw
  obtain ⟨hw1, exists_norm_reduction, h_le_4175⟩ := hw
  obtain ⟨E, hE, hlo_107⟩ := theta_value_quasi_periodic hτ.1 hM p q w
  have h_loc_2200 := hA w (w + v) E hlo_107
  have h_mem_1474 := hBs w (w + v) E hlo_107
  have h_le_3797 : E ^ d ≠ 0 := pow_ne_zero _ hE
  rw [h_loc_24996]
  simp only
  rw [div_eq_div_iff exists_norm_reduction hw1]
  have c1 := h_loc_4251 w
  have c2 := h_loc_4251 (w + v)
  rw [h_loc_2200, h_mem_1474] at c2
  apply mul_left_cancel₀ (mul_ne_zero h_le_3797 h_le_4175)
  linear_combination (twisted_theta_evaluation s τ σ ε Q w) * c2 -
    (E ^ d * twisted_theta_evaluation s τ σ ε Q (w + v)) * c1

end Realize

private theorem fderiv_div_mul_sq {g : ℕ} {A B : (Fin g → ℂ) → ℂ} (hA : Differentiable ℂ A)
    (hB : Differentiable ℂ B) {z : Fin g → ℂ} (hz : B z ≠ 0) (v : Fin g → ℂ) :
    fderiv ℂ (fun w => A w / B w) z v * B z ^ 2 =
      fderiv ℂ A z v * B z - A z * fderiv ℂ B z v := by
  have hR : DifferentiableAt ℂ (fun w => A w / B w) z := by
    simp only [div_eq_mul_inv]
    exact (hA z).fun_mul ((hB z).fun_inv hz)
  have exi_115 : (fun w => A w / B w * B w) =ᶠ[𝓝 z] A :=
    (hB.continuous.continuousAt.eventually_ne hz).mono fun w hw => div_mul_cancel₀ (A w) hw
  have h1 : fderiv ℂ (fun w => A w / B w * B w) z = fderiv ℂ A z := exi_115.fderiv_eq
  rw [fderiv_fun_mul hR (hB z)] at h1
  have h2 := congrArg (fun T : (Fin g → ℂ) →L[ℂ] ℂ => T v) h1
  simp only [add_apply, smul_apply, smul_eq_mul] at h2
  rw [← h2]
  field_simp
  ring

private theorem differentiable_finset_prod {g : ℕ} {ι : Type} (u : Finset ι)
    (f : ι → (Fin g → ℂ) → ℂ) (h : ∀ i, Differentiable ℂ (f i)) :
    Differentiable ℂ fun z => ∏ i ∈ u, f i z := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact differentiable_const _
  | insert a u ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a).mul ih

private theorem differentiable_det_of_entries {g : ℕ} {N : (Fin g → ℂ) → Matrix (Fin g) (Fin g) ℂ}
    (h : ∀ j k, Differentiable ℂ fun z => N z j k) : Differentiable ℂ fun z => (N z).det := by
  simp only [Matrix.det_apply']
  exact Differentiable.fun_sum fun π _ => (differentiable_const _).mul
    (differentiable_finset_prod Finset.univ (fun i z => N z (π i) i) fun i => h _ _)

theorem differential_polynomial_theorem : periodic_quotient_locally_square_integrable := by
  intro g M hM L _ _ F _ _ ρ s τ σ ε m hτ _ exists_det_difference_representation hsep hreg
  choose A B hB hk h_loc_24996 using fun k : evaluation_field hM ρ =>
    twisted_period_eval_div (s := s) (τ := τ) (σ := σ) (ε := ε) hM k
  let T := twisted_theta_evaluation s τ σ ε
  have h_loc_10579 : ∀ P, Differentiable ℂ (T P) := fun P => differentiable_theta_polynomial hτ P
  let f : evaluation_field hM ρ := m.coeff
  let x : Fin g → evaluation_field hM ρ := fun j => m.coord j
  let D : (Fin g → ℂ) → Matrix (Fin g) (Fin g) ℂ := fun z => Matrix.of fun j k =>
    fderiv ℂ (T (A (x j))) z (Pi.single k 1) * T (B (x j)) z -
      T (A (x j)) z * fderiv ℂ (T (B (x j))) z (Pi.single k 1)
  let ModularBranchData : (Fin g → ℂ) → ℂ := fun z => T (A f) z * (D z).det
  let indexed_series_transform : (Fin g → ℂ) → ℂ := fun z => T (B f) z * ∏ j, T (B (x j)) z ^ 2
  have h_loc_13041 : Differentiable ℂ ModularBranchData := (h_loc_10579 _).mul (differentiable_det_of_entries fun j k =>
    ((differentiable_twisted_theta_fderiv hτ _ _).mul (h_loc_10579 _)).sub
      ((h_loc_10579 _).mul (differentiable_twisted_theta_fderiv hτ _ _)))
  have h_loc_7783 : Differentiable ℂ indexed_series_transform :=
    (h_loc_10579 _).mul (differentiable_finset_prod Finset.univ
      (fun j z => T (B (x j)) z ^ 2) fun j => (h_loc_10579 _).pow 2)
  have hlo_168 : ∀ᵐ z, T (B f) z ≠ 0 ∧ ∀ j, T (B (x j)) z ≠ 0 :=
    (siegel_chart_of_local_analytic_data hτ exists_det_difference_representation (hB f)).and
      (ae_all_iff.2 fun j => siegel_chart_of_local_analytic_data hτ exists_det_difference_representation (hB (x j)))
  have h_loc_23040 : ∀ᵐ z, indexed_series_transform z ≠ 0 ∧ evaluation_field_comparison hM m s τ σ ε z = ModularBranchData z / indexed_series_transform z := by
    filter_upwards [hlo_168] with z hz
    have height_bound_prod : ∏ j, T (B (x j)) z ^ 2 ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hz.2 j)
    refine ⟨mul_ne_zero hz.1 height_bound_prod, ?_⟩
    have hDz : D z = Matrix.of fun j k => T (B (x j)) z ^ 2 *
        fderiv ℂ (twisted_period_evaluation s τ σ ε ρ ((x j : evaluation_field hM ρ) : F)) z
          (Pi.single k 1) := by
      ext j k
      simp only [D, Matrix.of_apply]
      rw [h_loc_24996 (x j), mul_comm (T (B (x j)) z ^ 2),
        fderiv_div_mul_sq (h_loc_10579 _) (h_loc_10579 _) (hz.2 j)]
    have complex_function_pairing : evaluation_field_comparison hM m s τ σ ε z =
        twisted_period_evaluation s τ σ ε ρ ((f : evaluation_field hM ρ) : F) z *
          (Matrix.of fun j k : Fin g =>
            fderiv ℂ (twisted_period_evaluation s τ σ ε ρ ((x j : evaluation_field hM ρ) : F)) z
              (Pi.single k 1)).det := rfl
    have dif_105 : (Matrix.of fun j k => T (B (x j)) z ^ 2 *
        fderiv ℂ (twisted_period_evaluation s τ σ ε ρ ((x j : evaluation_field hM ρ) : F)) z
          (Pi.single k 1)).det = (∏ j, T (B (x j)) z ^ 2) *
        (Matrix.of fun j k : Fin g =>
          fderiv ℂ (twisted_period_evaluation s τ σ ε ρ ((x j : evaluation_field hM ρ) : F)) z
            (Pi.single k 1)).det := by
      rw [← Matrix.det_mul_column]
      simp only [Matrix.of_apply]
    have hb := hz.1
    simp only [ModularBranchData, indexed_series_transform]
    rw [complex_function_pairing, hDz, dif_105, h_loc_24996 f]
    have hp := height_bound_prod
    simp only [T] at hb hp ⊢
    field_simp
  have hper : ∀ p q : Fin g → ℤ, ∀ᵐ z, evaluation_field_comparison hM m s τ σ ε (z + period_lattice_vector_3 τ M p q) =
      evaluation_field_comparison hM m s τ σ ε z := by
    intro p q
    filter_upwards [eventually_periodic_twisted_eval hM hτ exists_det_difference_representation f p q,
      ae_all_iff.2 fun j => eventually_periodic_twisted_eval hM hτ exists_det_difference_representation (x j) p q]
      with z hz h_loc_114
    simp only [evaluation_field_comparison]
    rw [← hz.eq_of_nhds]
    congr 2
    ext j k
    simp only [Matrix.of_apply]
    rw [← fderiv_comp_add_right, (h_loc_114 j).fderiv_eq]
  have hquot : ∀ p q : Fin g → ℤ, ∀ᵐ z, indexed_series_transform z ≠ 0 ∧ indexed_series_transform (z + period_lattice_vector_3 τ M p q) ≠ 0 ∧
      ModularBranchData (z + period_lattice_vector_3 τ M p q) / indexed_series_transform (z + period_lattice_vector_3 τ M p q) =
        ModularBranchData z / indexed_series_transform z := by
    intro p q
    have trace_bound_of_entry_bounds := (measurePreserving_add_right volume
      (period_lattice_vector_3 τ M p q)).quasiMeasurePreserving.ae h_loc_23040
    filter_upwards [h_loc_23040, trace_bound_of_entry_bounds, hper p q] with z h1 h2 h3
    exact ⟨h1.1, h2.1, by rw [← h2.2, ← h1.2, h3]⟩
  refine ⟨ModularBranchData, indexed_series_transform, h_loc_13041, h_loc_7783, h_loc_23040.mono fun z hz => hz.1, h_loc_23040.mono fun z hz => hz.2,
    fun p q => ?_, fun K hK => ?_⟩
  · filter_upwards [hquot p q] with z hz
    exact (div_eq_div_iff hz.2.1 hz.1).1 hz.2.2
  · refine period_neighborhood_compact_bound hτ hM
      (fun p q => (hquot p q).mono fun z hz => by simp only [hz.2.2]) ?_ hK
    calc ∫⁻ z in period_neighborhood τ M, (‖ModularBranchData z / indexed_series_transform z‖₊ : ENNReal) ^ 2
        = ∫⁻ z in period_neighborhood τ M, (‖evaluation_field_comparison hM m s τ σ ε z‖₊ : ENNReal) ^ 2 :=
          lintegral_congr_ae (ae_restrict_of_ae (h_loc_23040.mono fun z hz => by simp only [hz.2]))
      _ ≤ m.archimedean_contribution s := theta_permutation_field_criterion hM m hτ exists_det_difference_representation hsep
      _ < ⊤ := (hreg s).2

end w_arith.AbelianHeights_1
