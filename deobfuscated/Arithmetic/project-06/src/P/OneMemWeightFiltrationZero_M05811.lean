module
public import P.MapCoordinateEval_M81451

@[expose] public section

noncomputable section
namespace w_arith.V.CoprimeSumHypotheses.mv_polynomial_criterion_2
open MvPolynomial MultivariatePolynomial_2 Ari_102.Pri_101.PolynomialElimination_2 w_arith.exists_symplectic_action_with_shift.WittAuxiliaryPolynomial w_arith.exists_symplectic_action_with_shift.DifferentialExactness w_arith.V.EffectiveForm_1
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval)
open w_arith.exists_symplectic_action_with_shift.Core (MonicPlaneModel)
open Fintype (card)

section Section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def witt_coordinate_array_1 {σ S : Type} [DecidableEq σ] [CommRing S] {r' r : ℕ}
    (x : WittCoordinateLift p (σ ⊕ Fin r) S) (ν : (σ ⊕ Fin r) × Fin r' → WittVector p S) :
    σ ⊕ Fin r → Fin r' ⊕ Fin r → S :=
  fun l => Sum.elim (fun a => (x l).coeff 0 * (ν (l, a)).coeff 0)
    fun k => if l = .inr k then (x (.inr k)).coeff 0 else 0

def sum_variables_witt_coordinate_lift (K σ : Type) [Field K] (r' r : ℕ) :
    WittCoordinateLift p (σ ⊕ Fin r) (Pol_101 K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) :=
  fun l => exists_universal_support_polynomial p _ K (.inl l)

def universal_witt_coordinates (K σ : Type) [Field K] (r' r : ℕ) :
    (σ ⊕ Fin r) × Fin r' → WittVector p (Pol_101 K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) :=
  fun la => exists_universal_support_polynomial p _ K (.inr la)

def doubled_polynomial_atlas (K σ : Type) [Field K] [DecidableEq σ] (r' r w : ℕ) (Q : AnalyticCoordinateData K (m + 1) (σ ⊕ Fin r))
    (I : Mat_100 fun _ : Fin r' ⊕ Fin r => m + 1) :
    Pol_101 K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1 :=
  (polynomial_expression_bound_map_of_monomials p m (witt_coordinate_array_1 (sum_variables_witt_coordinate_lift (p := p) (m := m) K σ r' r) (universal_witt_coordinates K σ r' r))
    (weighted_sum_on_count_fibre p m w (shift p m (sum_variables_witt_coordinate_lift K σ r' r) Q))).coeff I

lemma witt_coordinate_lift_identity {K Ω σ : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq σ]
    {r' r : ℕ} (w : ℕ) (Q : AnalyticCoordinateData K (m + 1) (σ ⊕ Fin r)) (I : Mat_100 fun _ : Fin r' ⊕ Fin r => m + 1)
    (x : WittCoordinateLift p (σ ⊕ Fin r) Ω) (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω) :
    ev K _ (Sum.elim x ν) (doubled_polynomial_atlas (p := p) (m := m) K σ r' r w Q I) =
      (polynomial_expression_bound_map_of_monomials p m (witt_coordinate_array_1 x ν) (weighted_sum_on_count_fibre p m w (shift p m x Q))).coeff I := by
  classical
  set φ := ev K (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) (Sum.elim x ν) with hφ
  have hu : ∀ (v : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r') (j : ℕ), j < m + 1 →
      φ ((exists_universal_support_polynomial p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K v).coeff j) =
        (Sum.elim x ν v).coeff j := by
    intro v j hj
    have hX : (exists_universal_support_polynomial p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K v).coeff j =
        X (⟨(v, j), hj⟩ : RelationTerm fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) := by
      simp only [Ari_102.Pri_101.PolynomialElimination_2.exists_universal_support_polynomial, WittVector.coeff_mk, hj, ↓reduceDIte]
      rfl
    rw [hX, hφ]
    exact Ari_102.Pri_101.PolynomialElimination_2.ev_variable (p := p) (K := K) (Sum.elim x ν) _
  have hcols : (fun l k => (φ : _ →+* Ω)
      (witt_coordinate_array_1 (sum_variables_witt_coordinate_lift (p := p) (m := m) K σ r' r) (universal_witt_coordinates K σ r' r) l k)) =
      witt_coordinate_array_1 x ν := by
    funext l k
    rcases k with a | k
    · simp only [witt_coordinate_array_1, Sum.elim_inl, sum_variables_witt_coordinate_lift, universal_witt_coordinates, RingHom.coe_coe, map_mul]
      rw [hu _ 0 (Nat.succ_pos m), hu _ 0 (Nat.succ_pos m)]
      rfl
    · simp only [witt_coordinate_array_1, Sum.elim_inr, sum_variables_witt_coordinate_lift, RingHom.coe_coe]
      split_ifs
      · rw [hu _ 0 (Nat.succ_pos m)]
        rfl
      · exact map_zero _
  have hshift : shift p m (WittCoordinateLift.map (φ : _ →+* Ω) (sum_variables_witt_coordinate_lift (p := p) (m := m) K σ r' r)) Q =
      shift p m x Q := by
    refine shift_congr (fun l j hj => ?_) Q
    simp only [WittCoordinateLift.map, sum_variables_witt_coordinate_lift, WittVector.map_coeff, RingHom.coe_coe]
    rw [hu _ j hj]
    rfl
  have h1 : φ (doubled_polynomial_atlas (p := p) (m := m) K σ r' r w Q I) =
      ((polynomial_expression_bound_map_of_monomials p m (witt_coordinate_array_1 (sum_variables_witt_coordinate_lift (p := p) (m := m) K σ r' r) (universal_witt_coordinates K σ r' r))
        (weighted_sum_on_count_fibre p m w (shift p m (sum_variables_witt_coordinate_lift K σ r' r) Q))).map (φ : _ →+* Ω)).coeff I :=
    (coeff_map _ _ _).symm
  rw [h1, map_fraction_generators, map_weighted_sum_on_count_fiber, polynomial_hom_of_constants_and_variables φ, hshift, hcols]

lemma mem_unit_weight_filtration_mono {ι K : Type} [CommRing K] {dep : ι → ℕ} {γ γ' : ℝ} (h : γ ≤ γ')
    {f : Pol_101 K dep} (hf : f ∈ weight_filtration_1 p dep K 1 γ) : f ∈ weight_filtration_1 p dep K 1 γ' := by
  rw [mem_iff_support_weight_le] at hf ⊢
  exact fun a ha => (hf a ha).trans h

omit [Fact p.Prime] in
lemma unit_weight_nonneg {ι : Type} {dep : ι → ℕ} (a : Mat_100 dep) :
    0 ≤ finrank_adjoin_le_card_of_galois_labels p (1 : ι → ℝ) a := by
  rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply]
  exact Finset.sum_nonneg fun v _ => by
    simp only [Pi.one_apply, one_mul, exists_monic_division_degree_bound, nsmul_eq_mul]
    positivity

lemma one_mem_weight_filtration_zero_1 {ι K : Type} [CommRing K] {dep : ι → ℕ} :
    (1 : Pol_101 K dep) ∈ weight_filtration_1 p dep K 1 0 := by
  rw [mem_iff_support_weight_le]
  intro a ha
  have : a = 0 := by
    have h1 : (1 : Pol_101 K dep) = monomial 0 1 := rfl
    rw [h1] at ha
    simpa using support_monomial_subset ha
  subst this
  simp [finrank_adjoin_le_card_of_galois_labels]

lemma pow_mem_weight_filtration_2 {ι K : Type} [CommRing K] {dep : ι → ℕ} {γ : ℝ} {f : Pol_101 K dep}
    (hf : f ∈ weight_filtration_1 p dep K 1 γ) (n : ℕ) : f ^ n ∈ weight_filtration_1 p dep K 1 (n * γ) := by
  induction n with
  | zero => simpa using one_mem_weight_filtration_zero_1
  | succ n ih =>
    rw [pow_succ]
    have := mul_mem_weight_filtration_add_2 ih hf
    convert this using 2
    push_cast
    ring

lemma witt_variable_mem_weight_filtration {ι K : Type} [CommRing K] (v : RelationTerm fun _ : ι => m + 1)
    (wed_100 : v.1.2 = 0) : (X v : Pol_101 K fun _ : ι => m + 1) ∈ weight_filtration_1 p _ K 1 (1 / (p : ℝ) ^ m) := by
  rw [mem_iff_support_weight_le]
  intro a ha
  have : a = Finsupp.single v 1 := by simpa using support_monomial_subset ha
  subst this
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum_single_index, Pi.one_apply, one_mul, exists_monic_division_degree_bound, wed_100,
    one_smul, zero_add, pow_one, zero_smul]
  rw [pow_succ]
  field_simp
  rfl

lemma coeff_mul_mem_weight_filtration {ι κ K : Type} [CommRing K] {dep : ι → ℕ}
    {F G : Pol_101 (Pol_101 K dep) fun _ : κ => m + 1} {γ γ' : ℝ} (hF : ∀ b, F.coeff b ∈ weight_filtration_1 p dep K 1 γ)
    (hG : ∀ b, G.coeff b ∈ weight_filtration_1 p dep K 1 γ') : ∀ b, (F * G).coeff b ∈ weight_filtration_1 p dep K 1 (γ + γ') := by
  classical
  intro b
  rw [coeff_mul]
  exact Submodule.sum_mem _ fun x _ => mul_mem_weight_filtration_add_2 (hF _) (hG _)

lemma coeff_one_mem_weight_filtration {ι κ K : Type} [CommRing K] {dep : ι → ℕ} :
    ∀ b, (1 : Pol_101 (Pol_101 K dep) fun _ : κ => m + 1).coeff b ∈ weight_filtration_1 p dep K 1 0 := by
  classical
  intro b
  rw [coeff_one]
  split_ifs
  · exact one_mem_weight_filtration_zero_1
  · exact Submodule.zero_mem _

lemma polynomial_atlas_filtration_bound_1 {ι κ K : Type} [CommRing K] {dep : ι → ℕ}
    {F : Pol_101 (Pol_101 K dep) fun _ : κ => m + 1} {γ : ℝ} (hF : ∀ b, F.coeff b ∈ weight_filtration_1 p dep K 1 γ) (n : ℕ) :
    ∀ b, (F ^ n).coeff b ∈ weight_filtration_1 p dep K 1 (n * γ) := by
  induction n with
  | zero => simpa using coeff_one_mem_weight_filtration (p := p) (m := m)
  | succ n ih =>
    rw [pow_succ]
    intro b
    have := coeff_mul_mem_weight_filtration ih hF b
    convert this using 2
    push_cast
    ring

lemma prod_coeff_mem_weight_filtration_1 {ι κ K α : Type} [CommRing K] {dep : ι → ℕ}
    (s : Finset α) (F : α → Pol_101 (Pol_101 K dep) fun _ : κ => m + 1) (γ : α → ℝ)
    (hF : ∀ i ∈ s, ∀ b, (F i).coeff b ∈ weight_filtration_1 p dep K 1 (γ i)) :
    ∀ b, (∏ i ∈ s, F i).coeff b ∈ weight_filtration_1 p dep K 1 (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeff_one_mem_weight_filtration (p := p) (m := m)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact coeff_mul_mem_weight_filtration (hF i (Finset.mem_insert_self i s))
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

lemma eval_witt_lift_of_weight_bound {K σ : Type} [Field K] {r' r : ℕ} {γ : ℝ}
    {f : Pol_101 K fun _ : σ ⊕ Fin r => m + 1} (hf : f ∈ weight_filtration_1 p _ K 1 γ) :
    ev K _ (sum_variables_witt_coordinate_lift (p := p) (m := m) K σ r' r) f ∈ weight_filtration_1 p _ K 1 γ := by
  let φ : (RelationTerm fun _ : σ ⊕ Fin r => m + 1) →
      RelationTerm fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1 :=
    fun v => ⟨(.inl v.1.1, v.1.2), v.2⟩
  have hφ : Function.Injective φ := by
    intro v w h
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    simp only [φ, Prod.mk.injEq, Sum.inl.injEq] at h'
    exact Prod.ext h'.1 h'.2
  have he : ev K _ (sum_variables_witt_coordinate_lift (p := p) (m := m) K σ r' r) f = rename φ f := by
    have : ev K _ (sum_variables_witt_coordinate_lift (p := p) (m := m) K σ r' r) = rename φ := by
      apply MvPolynomial.algHom_ext
      intro v
      rw [Ari_102.Pri_101.PolynomialElimination_2.ev_variable, rename_X]
      simp only [sum_variables_witt_coordinate_lift, Ari_102.Pri_101.PolynomialElimination_2.exists_universal_support_polynomial, WittVector.coeff_mk]
      split_ifs with h
      · rfl
      · exact absurd v.2 h
    rw [this]
  classical
  rw [he, mem_iff_support_weight_le]
  rw [mem_iff_support_weight_le] at hf
  intro a ha
  rw [support_rename_of_injective hφ, Finset.mem_image] at ha
  obtain ⟨c, hc, rfl⟩ := ha
  refine le_trans (le_of_eq ?_) (hf c hc)
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  rfl

lemma elimination_bound_of_support {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] (d : ℕ)
    (Q : Pol_101 K fun _ : ι => m + 1) (hQ : ∀ b ∈ Q.support, ∀ l, exists_ring_maps_with_nilpotent_images p b l ≤ (d + 1) * p ^ m)
    (a : Mat_100 fun _ : ι => m + 1) :
    Ari_102.Pri_101.PolynomialElimination_2.D p K a Q ∈
      weight_filtration_1 p _ K 1 (((card ι * (d + 1) : ℕ) : ℝ) - finrank_adjoin_le_card_of_galois_labels p 1 a) := by
  rw [mem_iff_support_weight_le]
  intro c hc
  obtain ⟨b, hb, hlo_166⟩ := exists_support_of_derivative_support hc
  rw [adjoint_weight_one_eq_sum, adjoint_weight_one_eq_sum]
  have hsum : ∑ i, exists_ring_maps_with_nilpotent_images p b i = ∑ i, exists_ring_maps_with_nilpotent_images p c i + ∑ i, exists_ring_maps_with_nilpotent_images p a i := by
    rw [hlo_166]; simp [Finset.sum_add_distrib]
  have hb' : ∑ i, exists_ring_maps_with_nilpotent_images p b i ≤ card ι * ((d + 1) * p ^ m) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset ι) (exists_ring_maps_with_nilpotent_images p b) ((d + 1) * p ^ m)
      (fun i _ => hQ b hb i)
    simpa using this
  have hp : (0 : ℝ) < (p : ℝ) ^ m := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  rw [div_le_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
  have h1 : ((∑ i, exists_ring_maps_with_nilpotent_images p c i : ℕ) : ℝ) + ((∑ i, exists_ring_maps_with_nilpotent_images p a i : ℕ) : ℝ) ≤
      ((card ι * ((d + 1) * p ^ m) : ℕ) : ℝ) := by
    exact_mod_cast hsum ▸ hb'
  push_cast at h1 ⊢
  nlinarith

lemma universal_constant_coeff_mem {ι K : Type} [Field K] (i : ι) :
    (exists_universal_support_polynomial p (fun _ : ι => m + 1) K i).coeff 0 ∈ weight_filtration_1 p _ K 1 (1 / (p : ℝ) ^ m) := by
  have : (exists_universal_support_polynomial p (fun _ : ι => m + 1) K i).coeff 0 = X ⟨(i, 0), Nat.succ_pos m⟩ := by
    simp [Ari_102.Pri_101.PolynomialElimination_2.exists_universal_support_polynomial, WittVector.coeff_mk]
  rw [this]
  exact witt_variable_mem_weight_filtration _ rfl

lemma witt_lift_coordinate_formula {K σ : Type} [Field K] [DecidableEq σ] {r' r : ℕ}
    (l : σ ⊕ Fin r) (k : Fin r' ⊕ Fin r) :
    witt_coordinate_array_1 (sum_variables_witt_coordinate_lift (p := p) (m := m) K σ r' r) (universal_witt_coordinates K σ r' r) l k ∈
      weight_filtration_1 p _ K 1 (2 / (p : ℝ) ^ m) := by
  rcases k with a | k
  · have := mul_mem_weight_filtration_add_2 (universal_constant_coeff_mem (p := p) (m := m) (K := K) (Sum.inl l))
      (universal_constant_coeff_mem (p := p) (m := m) (K := K) (Sum.inr (l, a)))
    refine mem_unit_weight_filtration_mono (le_of_eq ?_) this
    ring
  · simp only [witt_coordinate_array_1, Sum.elim_inr]
    split_ifs
    · refine mem_unit_weight_filtration_mono ?_ (universal_constant_coeff_mem (p := p) (m := m) (K := K) _)
      have : (0 : ℝ) ≤ 1 / (p : ℝ) ^ m := by positivity
      have h2 : 2 / (p : ℝ) ^ m = 2 * (1 / (p : ℝ) ^ m) := by ring
      linarith
    · exact Submodule.zero_mem _

omit [Fact p.Prime] in
lemma constant_mul_variable_weight {ι κ K : Type} [CommRing K] {dep : ι → ℕ} {γ : ℝ} {c : Pol_101 K dep}
    (hc : c ∈ weight_filtration_1 p dep K 1 γ) (w : RelationTerm fun _ : κ => m + 1) (b : Mat_100 fun _ : κ => m + 1) :
    (C c * X w : Pol_101 (Pol_101 K dep) fun _ : κ => m + 1).coeff b ∈ weight_filtration_1 p dep K 1 γ := by
  classical
  rw [coeff_C_mul, coeff_X]
  split_ifs
  · rw [mul_one]; exact hc
  · rw [mul_zero]; exact Submodule.zero_mem _

lemma sum_witt_coordinates_eq {K σ : Type} [Field K] [DecidableEq σ] {r' r : ℕ}
    (v : RelationTerm fun _ : σ ⊕ Fin r => m + 1) (b : Mat_100 fun _ : Fin r' ⊕ Fin r => m + 1) :
    (∑ k, C (witt_coordinate_array_1 (sum_variables_witt_coordinate_lift (p := p) (m := m) K σ r' r) (universal_witt_coordinates K σ r' r) v.1.1 k ^
        p ^ v.1.2) * (X ⟨(k, v.1.2), v.2⟩ : Pol_101 _ fun _ : Fin r' ⊕ Fin r => m + 1)).coeff b ∈
      weight_filtration_1 p _ K 1 (2 * exists_monic_division_degree_bound p v) := by
  rw [coeff_sum]
  refine Submodule.sum_mem _ fun k _ => constant_mul_variable_weight ?_ _ _
  refine mem_unit_weight_filtration_mono (le_of_eq ?_) (pow_mem_weight_filtration_2 (witt_lift_coordinate_formula v.1.1 k) _)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [exists_monic_division_degree_bound]
  push_cast
  rw [pow_succ, pow_succ]
  field_simp

lemma coeff_mem_shifted_weight_filtration {K σ : Type} [Field K] [DecidableEq σ] {r' r : ℕ} {θ : ℝ}
    (F : Pol_101 (Pol_101 K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) fun _ : σ ⊕ Fin r => m + 1)
    (hF : ∀ a, F.coeff a ∈ weight_filtration_1 p _ K 1 (θ - finrank_adjoin_le_card_of_galois_labels p 1 a)) (exists_weighted_homogeneous_monic_relation : ∀ a ∈ F.support, finrank_adjoin_le_card_of_galois_labels p 1 a ≤ θ)
    (I : Mat_100 fun _ : Fin r' ⊕ Fin r => m + 1) :
    (polynomial_expression_bound_map_of_monomials p m (witt_coordinate_array_1 (sum_variables_witt_coordinate_lift (p := p) (m := m) K σ r' r) (universal_witt_coordinates K σ r' r))
      F).coeff I ∈
      weight_filtration_1 p _ K 1 (2 * θ) := by
  classical
  rw [F.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [polynomial_expression_bound_map_of_monomials, aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  have height_bound_prod := prod_coeff_mem_weight_filtration_1 (p := p) (m := m) (K := K) a.support _ (fun v => a v * (2 * exists_monic_division_degree_bound p v))
    (fun v _ => polynomial_atlas_filtration_bound_1 (sum_witt_coordinates_eq (K := K) (σ := σ) (r' := r') (r := r) v) (a v))
  have hC : ∀ b, (C (F.coeff a) : Pol_101 _ fun _ : Fin r' ⊕ Fin r => m + 1).coeff b ∈
      weight_filtration_1 p _ K 1 (θ - finrank_adjoin_le_card_of_galois_labels p 1 a) := by
    intro b
    rw [coeff_C]
    split_ifs
    · exact hF a
    · exact Submodule.zero_mem _
  have := coeff_mul_mem_weight_filtration hC height_bound_prod I
  refine mem_unit_weight_filtration_mono ?_ this
  have hsum : ∑ v ∈ a.support, (a v : ℝ) * (2 * exists_monic_division_degree_bound p v) = 2 * finrank_adjoin_le_card_of_galois_labels p 1 a := by
    simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hsum]
  have := exists_weighted_homogeneous_monic_relation a ha
  linarith

lemma witt_exponent_degree_bound {K σ : Type} [Field K] [Fintype σ] [DecidableEq σ] {r' r : ℕ}
    (D w : ℕ) (Q : AnalyticCoordinateData K (m + 1) (σ ⊕ Fin r))
    (hQ : ∀ a ∈ Q.support, ∀ l, exists_ring_maps_with_nilpotent_images p a l ≤ (D + 1) * p ^ m)
    (I : Mat_100 fun _ : Fin r' ⊕ Fin r => m + 1) :
    doubled_polynomial_atlas (p := p) (m := m) K σ r' r w Q I ∈
      weight_filtration_1 p _ K 1 (3 * (card (σ ⊕ Fin r) * (D + 1)) : ℕ) := by
  classical
  have h_ne_zero_1249 : (0 : ℝ) ≤ ((card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) := by positivity
  have hF : ∀ a, (weighted_sum_on_count_fibre p m w (shift p m (sum_variables_witt_coordinate_lift (p := p) (m := m) K σ r' r) Q)).coeff a ∈
      weight_filtration_1 p _ K 1 (((card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) - finrank_adjoin_le_card_of_galois_labels p 1 a) := by
    intro a
    rw [weighted_sum_on_count_fibre, coeff_weightedHomogeneousComponent]
    split_ifs
    · rw [fourier_coeff_translate]
      exact eval_witt_lift_of_weight_bound (elimination_bound_of_support D Q hQ a)
    · exact Submodule.zero_mem _
  have exists_weighted_homogeneous_monic_relation : ∀ a ∈ (weighted_sum_on_count_fibre p m w (shift p m (sum_variables_witt_coordinate_lift (p := p) (m := m) K σ r' r) Q)).support,
      finrank_adjoin_le_card_of_galois_labels p 1 a ≤ ((card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) := by
    intro a ha
    have eva_108 := mem_support_iff.mp ha
    have h := hF a
    rw [mem_iff_support_weight_le] at h
    obtain ⟨c, hc⟩ : ((weighted_sum_on_count_fibre p m w (shift p m (sum_variables_witt_coordinate_lift (p := p) (m := m) K σ r' r) Q)).coeff
        a).support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun h => eva_108 (support_eq_empty.mp h)
    have := h c hc
    have := unit_weight_nonneg (p := p) c
    linarith
  refine mem_unit_weight_filtration_mono ?_ (coeff_mem_shifted_weight_filtration _ hF exists_weighted_homogeneous_monic_relation I)
  push_cast
  push_cast at h_ne_zero_1249
  linarith

lemma linear_substitution_identity {ι S : Type} [Fintype ι] [DecidableEq ι] [CommRing S]
    (P : Pol_101 S fun _ : ι => m + 1) :
    polynomial_expression_bound_map_of_monomials p m (fun l k : ι => if l = k then (1 : S) else 0) P = P := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h : polynomial_expression_bound_map_of_monomials p m (fun l k : ι => if l = k then (1 : S) else 0) = AlgHom.id S _ := by
    apply MvPolynomial.algHom_ext
    intro v
    simp only [polynomial_expression_bound_map_of_monomials, aeval_X, AlgHom.id_apply]
    rw [Finset.sum_eq_single v.1.1]
    · simp
      rfl
    · intro k _ hk
      simp [Ne.symm hk, hp]
    · simp
  rw [h]
  rfl

lemma witt_lift_evaluation_formula (hInv : fraction_generator_specialization_condition) {K Ω σ κ : Type} [Field K] [CharP K p] [Field Ω]
    [Algebra K Ω] [Finite σ] [DecidableEq σ] [Fintype κ] {r' r : ℕ}
    (Q : AnalyticCoordinateData K (m + 1) (σ ⊕ Fin r)) (x : WittCoordinateLift p (σ ⊕ Fin r) Ω) (A : σ ⊕ Fin r → κ → Ω)
    (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω) (w : ℕ) (hx : ∀ l, (x l).coeff 0 ≠ 0)
    (hw : UniformSectionFrameBounds p m w (shift p m x Q)) (exists_bounded_automorphy_factor_1 : witt_jacobian_condition_1 p m K x fun l k => (x l).coeff 0 * A l k)
    (hlo_136 : ∀ z : σ → Ω, ∃ (b : κ → Ω) (b' : Fin r' → Ω),
      ∀ s, z s = ∑ k, A (.inl s) k * b k + ∑ a, (ν (.inl s, a)).coeff 0 * b' a)
    (hP : weighted_sum_on_count_fibre p m w (shift p m x Q) ≠ 0) :
    polynomial_expression_bound_map_of_monomials p m (witt_coordinate_array_1 x ν) (weighted_sum_on_count_fibre p m w (shift p m x Q)) ≠ 0 := by
  have := Fintype.ofFinite σ
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  intro hT
  apply hP
  choose map_polynomial_family_comp mixed_anticommutator h_ne_zero_1195 using fun l' : σ ⊕ Fin r => hlo_136 fun s =>
    (if (Sum.inl s : σ ⊕ Fin r) = l' then (1 : Ω) else 0) / (x (.inl s)).coeff 0
  let FilteredCoefficientConditions : Fin r' ⊕ Fin r → σ ⊕ Fin r → Ω := fun a l' => Sum.elim (fun a => mixed_anticommutator l' a)
    (fun k => (if (Sum.inr k : σ ⊕ Fin r) = l' then (1 : Ω) else 0) / (x (.inr k)).coeff 0 -
      ∑ a, (ν (.inr k, a)).coeff 0 * mixed_anticommutator l' a - ∑ k', A (.inr k) k' * map_polynomial_family_comp l' k') a
  let b : κ → σ ⊕ Fin r → Ω := fun k l' => map_polynomial_family_comp l' k
  have exists_residue_derivation_bounds : ∀ l l', (if l = l' then (1 : Ω) else 0) = ∑ a, witt_coordinate_array_1 x ν l a * FilteredCoefficientConditions a l' +
      ∑ k, algebraMap Ω Ω ((x l).coeff 0 * A l k) * b k l' := by
    intro l l'
    rcases l with s | k
    · have h := h_ne_zero_1195 l' s
      have hx0 := hx (.inl s)
      simp only [witt_coordinate_array_1, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, FilteredCoefficientConditions, b,
        reduceCtorEq, ite_false, zero_mul, Finset.sum_const_zero, add_zero,
        Algebra.algebraMap_self, RingHom.id_apply]
      have e1 : ∑ a, (x (.inl s)).coeff 0 * (ν (.inl s, a)).coeff 0 * mixed_anticommutator l' a +
          ∑ k, (x (.inl s)).coeff 0 * A (.inl s) k * map_polynomial_family_comp l' k = (x (.inl s)).coeff 0 *
          (∑ k, A (.inl s) k * map_polynomial_family_comp l' k + ∑ a, (ν (.inl s, a)).coeff 0 * mixed_anticommutator l' a) := by
        simp only [mul_add, Finset.mul_sum, mul_assoc]
        ring
      rw [e1, ← h]
      field_simp
    · have hx0 := hx (.inr k)
      simp only [witt_coordinate_array_1, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, FilteredCoefficientConditions, b,
        Algebra.algebraMap_self, RingHom.id_apply, Sum.inr.injEq, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      field_simp
      simp only [Finset.mul_sum, mul_assoc]
      ring
  have key := hInv p m K Ω (σ ⊕ Fin r) κ (σ ⊕ Fin r) Q x (fun l k => (x l).coeff 0 * A l k) w hw
    exists_bounded_automorphy_factor_1 Ω (fun l l' => ∑ a, witt_coordinate_array_1 x ν l a * FilteredCoefficientConditions a l') b
  have h_loc_24996 : (fun l a => ∑ a', witt_coordinate_array_1 x ν l a' * FilteredCoefficientConditions a' a +
      ∑ k, algebraMap Ω Ω ((fun l k => (x l).coeff 0 * A l k) l k) * b k a) =
      fun l k => if l = k then (1 : Ω) else 0 := by
    funext l a
    exact (exists_residue_derivation_bounds l a).symm
  rw [h_loc_24996, Algebra.algebraMap_self, MvPolynomial.map_id, linear_substitution_identity, ← map_linear_fraction_generators, hT, map_zero] at key
  exact key
end Section

end w_arith.V.CoprimeSumHypotheses.mv_polynomial_criterion_2
