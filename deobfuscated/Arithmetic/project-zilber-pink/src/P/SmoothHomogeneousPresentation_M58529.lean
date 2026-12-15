module
public import P.AnalyticMatrixBoundTransfer_M01925

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

namespace IntermediateFieldDifferential

open MvPolynomial MeasureTheory Filter Topology

section Analytic

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F}
  {hM : 0 < M}

noncomputable abbrev complex_polynomial_evaluation (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (P : MvPolynomial (Der_100 g M) L) : (Fin g → ℂ) → ℂ :=
  twisted_theta_evaluation i τ (Equiv.refl _) (fun _ => 1) P

noncomputable abbrev complex_coordinate_function (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F) (k : F) : (Fin g → ℂ) → ℂ :=
  twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ k

theorem complex_polynomial_evaluation_mul (P Q : MvPolynomial (Der_100 g M) L) (z : Fin g → ℂ) :
    complex_polynomial_evaluation i τ (P * Q) z = complex_polynomial_evaluation i τ P z * complex_polynomial_evaluation i τ Q z := by
  simp [complex_polynomial_evaluation, twisted_theta_evaluation, MvPolynomial.eval₂_mul]

theorem complex_eval_add (P Q : MvPolynomial (Der_100 g M) L) (z : Fin g → ℂ) :
    complex_polynomial_evaluation i τ (P + Q) z = complex_polynomial_evaluation i τ P z + complex_polynomial_evaluation i τ Q z := by
  simp [complex_polynomial_evaluation, twisted_theta_evaluation, MvPolynomial.eval₂_add]

theorem complex_eval_zero_of_relation (hρ : period_evaluation_compatible L i τ M F ρ)
    {P : MvPolynomial (Der_100 g M) L} (h : ρ P = 0) (z : Fin g → ℂ) :
    complex_polynomial_evaluation i τ P z = 0 := by
  have hP : P ∈ period_relation_ideal L i τ M := by
    rw [← show RingHom.ker ρ = period_relation_ideal L i τ M from hρ]
    exact h
  have h1 := congrFun (RingHom.mem_ker.1 hP) z
  rw [Pi.zero_apply, MvPolynomial.coe_eval₂Hom] at h1
  have h2 := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => the_102 M τ z c) P
  have h3 : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) = i := RingHom.ext fun _ => rfl
  rw [h3] at h2
  simp only [complex_polynomial_evaluation, twisted_theta_evaluation, Equiv.refl_apply, one_mul]
  rw [show (fun c => the_102 M τ z c) = (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z) ∘
    (fun c z => the_102 M τ z c) from rfl, ← h2]
  simpa using h1

theorem differentiable_complex_polynomial_evaluation
    (hθ : ∀ c, Differentiable ℂ fun z => the_102 M τ z c)
    (P : MvPolynomial (Der_100 g M) L) : Differentiable ℂ (complex_polynomial_evaluation i τ P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : complex_polynomial_evaluation i τ (MvPolynomial.C a : MvPolynomial (Der_100 g M) L) =
        fun _ => i a :=
      funext fun z => by simp [twisted_theta_evaluation]
    rw [this]
    exact differentiable_const _
  | add p q hp hq =>
    have : complex_polynomial_evaluation i τ (p + q) = fun z => complex_polynomial_evaluation i τ p z + complex_polynomial_evaluation i τ q z :=
      funext fun z => complex_eval_add p q z
    rw [this]
    exact hp.add hq
  | mul_X p c hp =>
    have : complex_polynomial_evaluation i τ (p * MvPolynomial.X c) =
        fun z => complex_polynomial_evaluation i τ p z * the_102 M τ z c := by
      funext z
      rw [complex_polynomial_evaluation_mul]
      simp [complex_polynomial_evaluation, twisted_theta_evaluation]
    rw [this]
    exact hp.mul (hθ c)

theorem exists_local_quotient_1 {hM : 0 < M} (k : evaluation_field hM ρ) :
    ∃ P Q : MvPolynomial (Der_100 g M) L, ρ Q ≠ 0 ∧ (k : F) = ρ P / ρ Q := by
  obtain ⟨k, hk⟩ := k
  simp only
  induction hk using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    by_cases h0 : ρ (MvPolynomial.X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0
    · exact ⟨0, 1, by simp, by simp [h0]⟩
    · exact ⟨MvPolynomial.X c, _, h0, rfl⟩
  | algebraMap x => exact ⟨MvPolynomial.C x, 1, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨P', Q', hQ', rfl⟩ := hy
    exact ⟨P * Q' + P' * Q, Q * Q', by simp [hQ, hQ'], by
      rw [div_add_div _ _ hQ hQ']; simp only [map_add, map_mul]; ring⟩
  | inv x _ hx =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    by_cases hP : ρ P = 0
    · exact ⟨0, 1, by simp, by simp [hP]⟩
    · exact ⟨Q, P, hP, by rw [inv_div]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨P', Q', hQ', rfl⟩ := hy
    exact ⟨P * P', Q * Q', by simp [hQ, hQ'], by rw [map_mul, map_mul, mul_div_mul_comm]⟩

structure SmoothHomogeneousPresentation (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F) : Prop where
  cone : period_evaluation_compatible L i τ M F ρ
  differentiable : ∀ c, Differentiable ℂ fun z => the_102 M τ z c
  outside_exceptional_set : ∀ Q, Q ∉ period_relation_ideal L i τ M →
    ∀ᵐ z, MvPolynomial.eval₂ i (fun c => the_102 M τ z c) Q ≠ 0

def complex_vector_filter (g : ℕ) : Filter (Fin g → ℂ) where
  sets := {s | ∃ U, IsOpen U ∧ volume Uᶜ = 0 ∧ U ⊆ s}
  univ_sets := ⟨Set.univ, isOpen_univ, by simp, subset_rfl⟩
  sets_of_superset := fun ⟨U, hU, h0, hs⟩ hst => ⟨U, hU, h0, hs.trans hst⟩
  inter_sets := fun ⟨U, hU, h0, hs⟩ ⟨V, hV, h_loc_23187, ht⟩ =>
    ⟨U ∩ V, hU.inter hV, by rw [Set.compl_inter]; exact measure_union_null h0 h_loc_23187,
      Set.inter_subset_inter hs ht⟩

theorem eventually_nhds_of_eventually_vector_filter {p : (Fin g → ℂ) → Prop} (h : ∀ᶠ z in complex_vector_filter g, p z) :
    ∀ᶠ z in complex_vector_filter g, ∀ᶠ w in 𝓝 z, p w := by
  obtain ⟨U, hU, h0, hs⟩ := h
  exact ⟨U, hU, h0, fun z hz => Filter.mem_of_superset (hU.mem_nhds hz) hs⟩

theorem ae_of_eventually {p : (Fin g → ℂ) → Prop} (h : ∀ᶠ z in complex_vector_filter g, p z) :
    ∀ᵐ z, p z := by
  obtain ⟨U, _, h0, hs⟩ := h
  exact measure_mono_null (fun z hz => fun hU => hz (hs hU)) h0

theorem eventually_ne_zero_of_nonzero_image (hS : SmoothHomogeneousPresentation i τ ρ)
    {Q : MvPolynomial (Der_100 g M) L} (hQ : ρ Q ≠ 0) :
    ∀ᶠ z in complex_vector_filter g, complex_polynomial_evaluation i τ Q z ≠ 0 := by
  have hrel : Q ∉ period_relation_ideal L i τ M := by
    rw [← show RingHom.ker ρ = period_relation_ideal L i τ M from hS.cone]
    exact hQ
  have hae := hS.outside_exceptional_set Q hrel
  have heq : ∀ z, complex_polynomial_evaluation i τ Q z =
      MvPolynomial.eval₂ i (fun c => the_102 M τ z c) Q := fun z => by
    simp [complex_polynomial_evaluation, twisted_theta_evaluation]
  refine ⟨{z | complex_polynomial_evaluation i τ Q z ≠ 0}, ?_, ?_, subset_rfl⟩
  · exact isOpen_ne_fun (differentiable_complex_polynomial_evaluation hS.differentiable Q).continuous continuous_const
  · rw [ae_iff] at hae
    convert hae using 2
    ext z
    simp [heq]

theorem evaluation_div (hS : SmoothHomogeneousPresentation i τ ρ) {k : F}
    {P Q : MvPolynomial (Der_100 g M) L} (hQ : ρ Q ≠ 0) (hk : k = ρ P / ρ Q) :
    ∀ᶠ z in complex_vector_filter g, complex_polynomial_evaluation i τ Q z ≠ 0 ∧
      complex_coordinate_function i τ ρ k z = complex_polynomial_evaluation i τ P z / complex_polynomial_evaluation i τ Q z := by
  classical
  have hex : ∃ PQ : MvPolynomial (Der_100 g M) L × MvPolynomial (Der_100 g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, hk⟩
  have hspec := hex.choose_spec
  have hR : ∀ z, complex_coordinate_function i τ ρ k z =
      complex_polynomial_evaluation i τ hex.choose.1 z / complex_polynomial_evaluation i τ hex.choose.2 z := by
    intro z
    simp only [complex_coordinate_function, twisted_period_evaluation]
    split_ifs
    rfl
  have hρ : ρ (hex.choose.1 * Q - P * hex.choose.2) = 0 := by
    have h2 : ρ hex.choose.1 / ρ hex.choose.2 = ρ P / ρ Q := hspec.2.symm.trans hk
    rw [div_eq_div_iff hspec.1 hQ] at h2
    rw [map_sub, map_mul, map_mul, h2, sub_self]
  have key : ∀ z, complex_polynomial_evaluation i τ hex.choose.1 z * complex_polynomial_evaluation i τ Q z =
      complex_polynomial_evaluation i τ P z * complex_polynomial_evaluation i τ hex.choose.2 z := by
    intro z
    have h0 := complex_eval_zero_of_relation hS.cone hρ z
    rw [← complex_polynomial_evaluation_mul, ← complex_polynomial_evaluation_mul]
    rw [← sub_eq_zero]
    simpa [complex_polynomial_evaluation, twisted_theta_evaluation, MvPolynomial.eval₂_sub] using h0
  filter_upwards [eventually_ne_zero_of_nonzero_image hS hQ, eventually_ne_zero_of_nonzero_image hS hspec.1]
    with z hz hz'
  refine ⟨hz, ?_⟩
  rw [hR z, div_eq_div_iff hz' hz]
  exact key z

abbrev evaluation_field_function (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (a : evaluation_field hM ρ) : (Fin g → ℂ) → ℂ :=
  twisted_period_evaluation i τ (Equiv.refl _) (fun _ => 1) ρ (a : F)

theorem complex_polynomial_evaluation_neg (P : MvPolynomial (Der_100 g M) L) (z : Fin g → ℂ) :
    complex_polynomial_evaluation i τ (-P) z = -complex_polynomial_evaluation i τ P z := by
  simp [complex_polynomial_evaluation, twisted_theta_evaluation, MvPolynomial.eval₂_neg]

theorem complex_evaluation_constant (l : L) (z : Fin g → ℂ) :
    complex_polynomial_evaluation i τ (MvPolynomial.C l : MvPolynomial (Der_100 g M) L) z = i l := by
  simp [complex_polynomial_evaluation, twisted_theta_evaluation]

theorem evaluation_field_function_add (hS : SmoothHomogeneousPresentation i τ ρ) (a b : evaluation_field hM ρ) :
    ∀ᶠ z in complex_vector_filter g, evaluation_field_function i τ (a + b) z = evaluation_field_function i τ a z + evaluation_field_function i τ b z := by
  obtain ⟨P, Q, hQ, ha⟩ := exists_local_quotient_1 a
  obtain ⟨P', Q', hQ', hb⟩ := exists_local_quotient_1 b
  have h_loc_969 : ρ (Q * Q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hQ'
  have hab : ((a + b : evaluation_field hM ρ) : F) = ρ (P * Q' + P' * Q) / ρ (Q * Q') := by
    change (a : F) + (b : F) = _
    rw [ha, hb, div_add_div _ _ hQ hQ']
    simp only [map_add, map_mul]
    ring
  filter_upwards [evaluation_div hS hQ ha, evaluation_div hS hQ' hb,
    evaluation_div hS h_loc_969 hab] with z h1 h2 h3
  change complex_coordinate_function i τ ρ _ z = complex_coordinate_function i τ ρ _ z + complex_coordinate_function i τ ρ _ z
  rw [h1.2, h2.2, h3.2, complex_eval_add, complex_polynomial_evaluation_mul, complex_polynomial_evaluation_mul, complex_polynomial_evaluation_mul]
  have := h1.1
  have := h2.1
  field_simp

theorem evaluation_field_mul (hS : SmoothHomogeneousPresentation i τ ρ) (a b : evaluation_field hM ρ) :
    ∀ᶠ z in complex_vector_filter g, evaluation_field_function i τ (a * b) z = evaluation_field_function i τ a z * evaluation_field_function i τ b z := by
  obtain ⟨P, Q, hQ, ha⟩ := exists_local_quotient_1 a
  obtain ⟨P', Q', hQ', hb⟩ := exists_local_quotient_1 b
  have h_loc_969 : ρ (Q * Q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hQ'
  have hab : ((a * b : evaluation_field hM ρ) : F) = ρ (P * P') / ρ (Q * Q') := by
    change (a : F) * (b : F) = _
    rw [ha, hb, map_mul, map_mul, mul_div_mul_comm]
  filter_upwards [evaluation_div hS hQ ha, evaluation_div hS hQ' hb,
    evaluation_div hS h_loc_969 hab] with z h1 h2 h3
  change complex_coordinate_function i τ ρ _ z = complex_coordinate_function i τ ρ _ z * complex_coordinate_function i τ ρ _ z
  rw [h1.2, h2.2, h3.2, complex_polynomial_evaluation_mul, complex_polynomial_evaluation_mul, mul_div_mul_comm]

theorem eventually_eval_neg (hS : SmoothHomogeneousPresentation i τ ρ) (a : evaluation_field hM ρ) :
    ∀ᶠ z in complex_vector_filter g, evaluation_field_function i τ (-a) z = -evaluation_field_function i τ a z := by
  obtain ⟨P, Q, hQ, ha⟩ := exists_local_quotient_1 a
  have hna : ((-a : evaluation_field hM ρ) : F) = ρ (-P) / ρ Q := by
    change -(a : F) = _
    rw [ha, map_neg, neg_div]
  filter_upwards [evaluation_div hS hQ ha, evaluation_div hS hQ hna] with z h1 h2
  change complex_coordinate_function i τ ρ _ z = -complex_coordinate_function i τ ρ _ z
  rw [h1.2, h2.2, complex_polynomial_evaluation_neg, neg_div]

theorem evaluation_field_function_inv (hS : SmoothHomogeneousPresentation i τ ρ) (a : evaluation_field hM ρ) :
    ∀ᶠ z in complex_vector_filter g, evaluation_field_function i τ a⁻¹ z = (evaluation_field_function i τ a z)⁻¹ := by
  obtain ⟨P, Q, hQ, ha⟩ := exists_local_quotient_1 a
  by_cases hP : ρ P = 0
  · have ha0 : (a : F) = 0 := by rw [ha, hP, zero_div]
    have hia : ((a⁻¹ : evaluation_field    hM ρ) : F) = ρ 0 / ρ 1 := by
      change (a : F)⁻¹ = _
      rw [ha0, map_zero, zero_div, inv_zero]
    have hlo_156 : ρ (1 : MvPolynomial (Der_100 g M) L) ≠ 0 := by simp
    have ha' : (a : F) = ρ 0 / ρ 1 := by rw [ha0, map_zero, zero_div]
    filter_upwards [evaluation_div       hS hlo_156 ha', evaluation_div hS hlo_156 hia] with z h1 h2
    change complex_coordinate_function i τ ρ _ z =    (complex_coordinate_function i τ ρ _ z)⁻¹
    rw [h1.2, h2.2]
    simp [complex_polynomial_evaluation, twisted_theta_evaluation]
  · have hia : ((a⁻¹ : evaluation_field hM ρ) : F) = ρ Q / ρ P := by
      change (a : F)⁻¹ = _
      rw [ha, inv_div]
    filter_upwards [evaluation_div hS hQ ha, evaluation_div hS hP hia] with z h1 h2
    change complex_coordinate_function i τ ρ _ z = (complex_coordinate_function i τ ρ _ z)⁻¹
    rw [h1.2, h2.2, inv_div]

theorem evaluation_extends_embedding (hS : SmoothHomogeneousPresentation i τ ρ) (l : L) :
    ∀ᶠ z in complex_vector_filter g,
      evaluation_field_function i τ (algebraMap L (evaluation_field hM ρ) l) z = i l := by
  have hlo_156 : ρ (1 : MvPolynomial (Der_100 g M) L) ≠ 0 := by simp
  have hl : ((algebraMap L (evaluation_field hM ρ) l : evaluation_field hM ρ) : F) =
      ρ (MvPolynomial.C l) / ρ 1 := by
    rw [map_one, div_one, MvPolynomial.algHom_C]
    rfl
  filter_upwards [evaluation_div hS hlo_156 hl] with z h1
  change complex_coordinate_function i τ ρ _ z = _
  rw [h1.2, complex_evaluation_constant]
  simp [complex_polynomial_evaluation, twisted_theta_evaluation]

theorem eventually_evaluation_ne_zero (hS : SmoothHomogeneousPresentation i τ ρ) {a : evaluation_field hM ρ} (ha : a ≠ 0) :
    ∀ᶠ z in complex_vector_filter g, evaluation_field_function i τ a z ≠ 0 := by
  obtain ⟨P, Q, hQ, hPQ⟩ := exists_local_quotient_1 a
  have hP : ρ P ≠ 0 := by
    intro hP
    apply ha
    apply Subtype.ext
    change (a : F) = 0
    rw [hPQ, hP, zero_div]
  filter_upwards [evaluation_div hS hQ hPQ, eventually_ne_zero_of_nonzero_image hS hP] with z h1 h2
  change complex_coordinate_function i τ ρ _ z ≠ 0
  rw [h1.2]
  exact div_ne_zero h2 h1.1

theorem eventually_differentiable_evaluation (hS : SmoothHomogeneousPresentation i τ ρ) (a : evaluation_field hM ρ) :
    ∀ᶠ z in complex_vector_filter g, DifferentiableAt ℂ (evaluation_field_function i τ a) z := by
  obtain ⟨P, Q, hQ, hPQ⟩ := exists_local_quotient_1 a
  filter_upwards [eventually_nhds_of_eventually_vector_filter (evaluation_div hS hQ hPQ)] with z hz
  have hd : DifferentiableAt ℂ (fun w => complex_polynomial_evaluation i τ P w * (complex_polynomial_evaluation i τ Q w)⁻¹) z :=
    ((differentiable_complex_polynomial_evaluation hS.differentiable P) z).mul
      (((differentiable_complex_polynomial_evaluation hS.differentiable Q) z).inv hz.self_of_nhds.1)
  exact hd.congr_of_eventuallyEq (hz.mono fun w hw => by
    change complex_coordinate_function i τ ρ _ w = complex_polynomial_evaluation i τ P w * (complex_polynomial_evaluation i τ Q w)⁻¹
    rw [← div_eq_mul_inv]; exact hw.2)

theorem evaluation_field_function_sum (hS : SmoothHomogeneousPresentation i τ ρ) {ι : Type} (s : Finset ι)
    (f : ι → evaluation_field hM ρ) :
    ∀ᶠ z in complex_vector_filter g, evaluation_field_function i τ (∑ j ∈ s, f j) z = ∑ j ∈ s, evaluation_field_function i τ (f j) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [evaluation_extends_embedding (hM := hM) hS 0] with z hz
    simpa using hz
  | @insert j s hj ih =>
    filter_upwards [ih, evaluation_field_function_add hS (f j) (∑ j ∈ s, f j)] with z h1 h2
    rw [Finset.sum_insert hj, Finset.sum_insert hj, h2, h1]

theorem evaluation_field_function_prod (hS : SmoothHomogeneousPresentation i τ ρ) {ι : Type} (s : Finset ι)
    (f : ι → evaluation_field hM ρ) :
    ∀ᶠ z in complex_vector_filter g, evaluation_field_function i τ (∏ j ∈ s, f j) z = ∏ j ∈ s, evaluation_field_function i τ (f j) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [evaluation_extends_embedding (hM := hM) hS 1] with z hz
    simpa using hz
  | @insert j s hj ih =>
    filter_upwards [ih, evaluation_field_mul hS (f j) (∏ j ∈ s, f j)] with z h1 h2
    rw [Finset.prod_insert hj, Finset.prod_insert hj, h2, h1]

theorem eventually_evaluation_pow (hS : SmoothHomogeneousPresentation i τ ρ) (a : evaluation_field hM ρ) (n : ℕ) :
    ∀ᶠ z in complex_vector_filter g, evaluation_field_function i τ (a ^ n) z = evaluation_field_function i τ a z ^ n := by
  filter_upwards [evaluation_field_function_prod hS (Finset.range n) (fun _ => a)] with z hz
  simpa [Finset.prod_const, Finset.card_range] using hz

theorem evaluation_field_function_det (hS : SmoothHomogeneousPresentation i τ ρ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (evaluation_field hM ρ)) :
    ∀ᶠ z in complex_vector_filter g,
      evaluation_field_function i τ A.det z = (Matrix.of fun j k => evaluation_field_function i τ (A j k) z).det := by
  classical
  have hP : ∀ᶠ z in complex_vector_filter g, ∀ σ : Equiv.Perm (Fin n),
      evaluation_field_function i τ (Equiv.Perm.sign σ • ∏ j, A (σ j) j) z =
        Equiv.Perm.sign σ • ∏ j, evaluation_field_function i τ (A (σ j) j) z := by
    rw [Filter.eventually_all]
    intro σ
    filter_upwards [evaluation_field_function_prod hS Finset.univ (fun j => A (σ j) j),
      eventually_eval_neg hS (∏ j, A (σ j) j)] with z h1 h2
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h, one_smul, one_smul, h1]
    · rw [h, Units.neg_smul, one_smul, Units.neg_smul, one_smul, h2, h1]
  filter_upwards [hP, evaluation_field_function_sum hS Finset.univ
    (fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ • ∏ j, A (σ j) j)] with z h1 h2
  rw [Matrix.det_apply, Matrix.det_apply, h2]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [h1 σ]
  simp only [Matrix.of_apply]

end Analytic

end IntermediateFieldDifferential

end w_arith.AbelianHeights_1
