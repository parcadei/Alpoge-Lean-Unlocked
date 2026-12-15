import P.FgAdjoinAndIsTranscendenceBasis_M77592
import P.AlgebraicSizeBound_M05828

namespace ind_102

variable {A : Type} [Primcodable A]
  {P Q : A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop}

def cont_diff_at_complex_linear_apply {Ω : Type} (w : List Ω) (v : ℕ → Ω) (i : ℕ) : Ω := w.getD i (v (i - w.length))

theorem empty_list_action {Ω : Type} (v : ℕ → Ω) : cont_diff_at_complex_linear_apply [] v = v := by
  funext i; simp [cont_diff_at_complex_linear_apply]

theorem complex_linear_differential {Ω : Type} (x : Ω) (w : List Ω) (v : ℕ → Ω) :
    cont_diff_at_complex_linear_apply (x :: w) v = fun i => Nat.casesOn i x (cont_diff_at_complex_linear_apply w v) := by
  funext i; cases i <;> simp [cont_diff_at_complex_linear_apply]

theorem list_coordinate_eq_get {Ω : Type} {w : List Ω} (v : ℕ → Ω) {i : ℕ} (h : i < w.length) :
    cont_diff_at_complex_linear_apply w v i = w[i] := by
  simp [cont_diff_at_complex_linear_apply, h]

theorem iterated_transform_add {Ω : Type} {w : List Ω} {n : ℕ} (h : w.length = n) (v : ℕ → Ω) (i : ℕ) :
    cont_diff_at_complex_linear_apply w v (n + i) = v i := by
  subst h; simp [cont_diff_at_complex_linear_apply]

theorem uniform_padic_predicate.finite_condition_congr (h : uniform_padic_predicate P) (e : ∀ a p [Fact p.Prime] v, P a p v ↔ Q a p v) :
    uniform_padic_predicate Q := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨φ, hφ, fun a p _ v => (e a p v).symm.trans (h a p v)⟩

theorem uniform_padic_predicate.prime_power_window_not (h : uniform_padic_predicate P) : uniform_padic_predicate fun a p _ v => ¬ P a p v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun a => .not (φ a), val_166.computable_nat_pair (Computable.const 3) hφ,
    fun a p _ v => by simp only [h, FormalPointLift.IsSaturated_1]⟩

theorem uniform_padic_predicate.eve_100 (h : uniform_padic_predicate P) (h' : uniform_padic_predicate Q) :
    uniform_padic_predicate fun a p _ v => P a p v ∧ Q a p v := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, hψ, h'⟩ := h'
  exact ⟨fun a => .and (φ a) (ψ a), val_166.computable_nat_pair (Computable.const 4) (val_166.computable_nat_pair hφ hψ),
    fun a p _ v => by simp only [h, h', FormalPointLift.IsSaturated_1]⟩

theorem uniform_padic_predicate.comp {B : Type} [Primcodable B] (h : uniform_padic_predicate P) {g : B → A}
    (hg : Computable g) {l : B → List ℕ} (hl : Computable l) :
    uniform_padic_predicate fun b p _ v => P (g b) p fun i => v ((l b).getD i 0) := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun b => .exists_polynomial_lift_with_support (l b) (φ (g b)),
    val_166.computable_nat_pair (Computable.const 6) (val_166.computable_nat_pair (val_166.polynomial_family_assignment hl) (hφ.comp hg)),
    fun a p _ v => by simp only [h, FormalPointLift.IsSaturated_1]⟩

theorem uniform_padic_predicate.index {B : Type} [Primcodable B] (h : uniform_padic_predicate P) {g : B → A}
    (hg : Computable g) : uniform_padic_predicate fun b p _ v => P (g b) p v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun b => φ (g b), hφ.comp hg, fun a p _ v => h _ p v⟩

theorem uniform_padic_predicate.const {q : A → Prop} (hq : ComputablePred q) :
    uniform_padic_predicate fun a _ _ _ => q a := by
  classical
  exact ((tensor_prime_condition.computable_ite hq tensor_prime_condition.exists_bounded_local_ideal_expansion tensor_prime_condition.tendsto_of_flat_valuation_transfer).eq tensor_prime_condition.exists_bounded_local_ideal_expansion).finite_condition_congr fun a p _ v => by
    by_cases h : q a <;> simp [h]

theorem exists_saturated_word (p : ℕ) [Fact p.Prime] (n : ℕ) (φ : FormalPointLift) (v : ℕ → PadicAlgCl p) :
    (FormalPointLift.ex^[n] φ).IsSaturated_1 p v ↔ ∃ w : List (PadicAlgCl p), w.length = n ∧ φ.IsSaturated_1 p (cont_diff_at_complex_linear_apply w v) := by
  induction n generalizing φ with
  | zero => simp [empty_list_action]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    constructor
    · rintro ⟨w, hw, x, hx⟩
      exact ⟨x :: w, by simp [hw], by rwa [complex_linear_differential]⟩
    · rintro ⟨_ | ⟨x, w⟩, hw, hx⟩
      · simp at hw
      · exact ⟨w, by simpa using hw, x, by rwa [complex_linear_differential] at hx⟩

theorem uniform_padic_predicate.exists_padic_list_of_length (h : uniform_padic_predicate P) {n : A → ℕ} (hn : Computable n) :
    uniform_padic_predicate fun a p _ v => ∃ w : List (PadicAlgCl p), w.length = n a ∧ P a p (cont_diff_at_complex_linear_apply w v) := by
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨fun a => FormalPointLift.ex^[n a] (φ a), (val_166.iterate (h := fun _ c => Nat.pair 5 c)
    (val_166.computable_nat_pair (Computable.const 5) Computable.snd) hn hφ).of_eq fun a => ?_,
    fun a p _ v => by simp only [h, exists_saturated_word]⟩
  beta_reduce
  induction n a with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, FormalPointLift.exists_bounded_projection_code]

theorem uniform_padic_predicate.uniform_padic_forall_list {B : Type} [Primcodable B]
    {R : A × B → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop} (h : uniform_padic_predicate R)
    {l : A → List B} (hl : Computable l) :
    uniform_padic_predicate fun a p _ v => ∀ b ∈ l a, R (a, b) p v := by
  obtain ⟨φ, hφ, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .and (φ (a, b)) s) (.eq (.nat 0) (.nat 0)),
    (val_166.foldr hl (h := fun a b s => Nat.pair 4 (Nat.pair (φ (a, b)).exists_bounded_projection_code s))
      (s := fun _ => (FormalPointLift.eq (.nat 0) (.nat 0)).exists_bounded_projection_code)
      (val_166.computable_nat_pair (Computable.const 4) (val_166.computable_nat_pair
        (hφ.comp (Computable.fst.pair (val_166.exists_level_three_translate Computable.snd))) (val_166.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a p _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [FormalPointLift.IsSaturated_1]
    | cons b l ih => rw [List.forall_mem_cons, ih, h]; rfl

theorem uniform_padic_predicate.lattice_spanning_witness_of_partition (h : uniform_padic_predicate P) (h' : uniform_padic_predicate Q) :
    uniform_padic_predicate fun a p _ v => P a p v ∨ Q a p v :=
  (h.prime_power_window_not.eve_100 h'.prime_power_window_not).prime_power_window_not.finite_condition_congr fun _ _ _ _ => by tauto

theorem uniform_padic_predicate.projective_point_condition_mono (h : uniform_padic_predicate P) (h' : uniform_padic_predicate Q) :
    uniform_padic_predicate fun a p _ v => P a p v → Q a p v :=
  (h.eve_100 h'.prime_power_window_not).prime_power_window_not.finite_condition_congr fun _ _ _ _ => by tauto

theorem uniform_padic_predicate.iff (h : uniform_padic_predicate P) (h' : uniform_padic_predicate Q) :
    uniform_padic_predicate fun a p _ v => P a p v ↔ Q a p v :=
  ((h.projective_point_condition_mono h').eve_100 (h'.projective_point_condition_mono h)).finite_condition_congr fun _ _ _ _ => by tauto

theorem uniform_padic_predicate.padic_list_evaluation (h : uniform_padic_predicate P) {n : A → ℕ} (hn : Computable n) :
    uniform_padic_predicate fun a p _ v => ∀ w : List (PadicAlgCl p), w.length = n a → P a p (cont_diff_at_complex_linear_apply w v) :=
  (h.prime_power_window_not.exists_padic_list_of_length hn).prime_power_window_not.finite_condition_congr fun _ _ _ _ => by simp

theorem uniform_padic_predicate.bounded_complexity_exists_mem {B : Type} [Primcodable B] {R : prime_indexed_family (A × B)} (h : uniform_padic_predicate R)
    {l : A → List B} (hl : Computable l) : uniform_padic_predicate fun a p _ v => ∃ b ∈ l a, R (a, b) p v :=
  (h.prime_power_window_not.uniform_padic_forall_list hl).prime_power_window_not.finite_condition_congr fun _ _ _ _ => by simp

theorem uniform_padic_predicate.polynomial_relation_bounded_forall {R : prime_indexed_family (A × ℕ)} (h : uniform_padic_predicate R) {n : A → ℕ} (hn : Computable n) :
    uniform_padic_predicate fun a p _ v => ∀ i < n a, R (a, i) p v :=
  (h.uniform_padic_forall_list (val_166.exists_preimage_of_polynomial_relation hn)).finite_condition_congr fun _ _ _ _ => by simp

theorem uniform_padic_predicate.polynomial_pair_bounded_exists {R : prime_indexed_family (A × ℕ)} (h : uniform_padic_predicate R) {n : A → ℕ} (hn : Computable n) :
    uniform_padic_predicate fun a p _ v => ∃ i < n a, R (a, i) p v :=
  (h.bounded_complexity_exists_mem (val_166.exists_preimage_of_polynomial_relation hn)).finite_condition_congr fun _ _ _ _ => by simp

theorem uniform_padic_predicate.polynomial_pair_relation_forall_finite {ι : Type} [Finite ι] {R : ι → prime_indexed_family A} (h : ∀ i, uniform_padic_predicate (R i)) :
    uniform_padic_predicate fun a p _ v => ∀ i, R i a p v := by
  classical
  have := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, uniform_padic_predicate fun a p _ v => ∀ i ∈ s, R i a p v from
    (this Finset.univ).finite_condition_congr fun _ _ _ _ => by simp
  intro s
  induction s using Finset.induction_on with
  | empty => exact (tensor_prime_condition.exists_bounded_local_ideal_expansion.eq tensor_prime_condition.exists_bounded_local_ideal_expansion).finite_condition_congr fun _ _ _ _ => by simp
  | insert i s _ ih => exact ((h i).eve_100 ih).finite_condition_congr fun _ _ _ _ => by simp

theorem uniform_padic_predicate.uniform_padic_exists {ι : Type} [Finite ι] {R : ι → prime_indexed_family A} (h : ∀ i, uniform_padic_predicate (R i)) :
    uniform_padic_predicate fun a p _ v => ∃ i, R i a p v :=
  (uniform_padic_predicate.polynomial_pair_relation_forall_finite fun i => (h i).prime_power_window_not).prime_power_window_not.finite_condition_congr fun _ _ _ _ => by simp

section
open Polynomial

noncomputable def tensor_prime_condition_transform {Ω : Type} [Field Ω] (n : ℕ) (u : ℕ → Ω) (z : Ω) : Ω :=
  ∑ i ∈ Finset.range n, u i * z ^ i

theorem coefficient_sum_eq_aeval {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {n : ℕ} {u : ℕ → Ω} {g : F[X]}
    (hg : g.degree < n) (h : ∀ i < n, u i = algebraMap F Ω (g.coeff i)) :
    tensor_prime_condition_transform n u = fun z => aeval z g := by
  funext z
  by_cases symmetric_shear_conjugation : g = 0
  · subst symmetric_shear_conjugation
    exact (Finset.sum_eq_zero fun i hi => by simp [h i (Finset.mem_range.1 hi)]).trans
      (map_zero _).symm
  rw [aeval_eq_sum_range' ((natDegree_lt_iff_degree_lt symmetric_shear_conjugation).2 hg)]
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi), Algebra.smul_def]

theorem tensor_prime_condition.tensor_prime_condition_transform {F : MonotoneTensorFunctional A} (h : tensor_prime_condition F) {n : A → ℕ} (hn : Computable n) :
    tensor_prime_condition fun a p _ v => tensor_prime_condition_transform (n a) v (F a p v) :=
  tensor_prime_condition.compatible_transform_sum_range ((tensor_prime_condition.exists_complex_lattice_realization Computable.snd).mul ((h.comp Computable.fst).pow Computable.snd)) hn

theorem uniform_padic_predicate.uniform_padic_predicate_of_computable_1 {n : A → ℕ} (hn : Computable n)
    {C : A → ∀ (p : ℕ) [Fact p.Prime], ℕ → PadicAlgCl p → Prop}
    {R : A → ∀ (p : ℕ) [Fact p.Prime], (PadicAlgCl p → PadicAlgCl p) → (ℕ → PadicAlgCl p) → Prop}
    (hC : uniform_padic_predicate fun (x : A × ℕ) p _ v => C x.1 p x.2 (v x.2))
    (hR : uniform_padic_predicate fun a p _ v => R a p (tensor_prime_condition_transform (n a) v) fun i => v (n a + i)) :
    uniform_padic_predicate fun a p _ v => ∃ g : ℚ_[p][X], g.degree < n a ∧
      (∀ i < n a, C a p i (algebraMap ℚ_[p] (PadicAlgCl p) (g.coeff i))) ∧
      R a p (fun z => aeval z g) v := by
  refine (((((tensor_prime_condition.exists_complex_lattice_realization Computable.snd).exists_valuation_adapted_coordinates.eve_100 hC).polynomial_relation_bounded_forall hn).eve_100 hR).exists_padic_list_of_length hn).finite_condition_congr
    fun a p _ v => ⟨?_, ?_⟩
  · rintro ⟨w, hw, h1, h2⟩
    choose! c hc using fun i hi => (h1 i hi).1
    have co_mul_vec_eq_map_of_real_mul_vec : ∀ i < n a, cont_diff_at_complex_linear_apply w v i = algebraMap ℚ_[p] (PadicAlgCl p)
        ((∑ i ∈ Finset.range (n a), monomial i (c i)).coeff i) := fun i hi => by
      simp [coeff_monomial, hi, hc i hi]
    have hd : (∑ i ∈ Finset.range (n a), monomial i (c i)).degree < n a :=
      (degree_lt_iff_coeff_zero _ _).2 fun m hm => by
        simp [coeff_monomial, hm]
    refine ⟨_, hd, fun i hi => co_mul_vec_eq_map_of_real_mul_vec i hi ▸ (h1 i hi).2, ?_⟩
    simpa only [coefficient_sum_eq_aeval hd co_mul_vec_eq_map_of_real_mul_vec, iterated_transform_add hw] using h2
  · rintro ⟨g, hg, h1, h2⟩
    have hw : ((List.range (n a)).map fun i =>
      algebraMap ℚ_[p] (PadicAlgCl p) (g.coeff i)).length = n a := by simp
    have co_mul_vec_eq_map_of_real_mul_vec : ∀ i < n a, cont_diff_at_complex_linear_apply ((List.range (n a)).map fun i =>
        algebraMap ℚ_[p] (PadicAlgCl p) (g.coeff i)) v i =
        algebraMap ℚ_[p] (PadicAlgCl p) (g.coeff i) := fun i hi => by
      rw [list_coordinate_eq_get _ (hw.symm ▸ hi)]; simp
    refine ⟨_, hw, fun i hi => ⟨⟨_, (co_mul_vec_eq_map_of_real_mul_vec i hi).symm⟩, (co_mul_vec_eq_map_of_real_mul_vec i hi).symm ▸ h1 i hi⟩, ?_⟩
    simpa only [coefficient_sum_eq_aeval hg co_mul_vec_eq_map_of_real_mul_vec, iterated_transform_add hw] using h2

theorem uniform_padic_predicate.uniform_padic_predicate_split {n : A → ℕ} (hn : Computable n)
    {R : A → ∀ (p : ℕ) [Fact p.Prime], (PadicAlgCl p → PadicAlgCl p) → (ℕ → PadicAlgCl p) → Prop}
    (hR : uniform_padic_predicate fun a p _ v => R a p (tensor_prime_condition_transform (n a) v) fun i => v (n a + i)) :
    uniform_padic_predicate fun a p _ v => ∃ g : ℚ_[p][X], g.degree < n a ∧ R a p (fun z => aeval z g) v :=
  (uniform_padic_predicate.uniform_padic_predicate_of_computable_1 hn (C := fun _ _ _ _ z => z = z)
    ((tensor_prime_condition.exists_complex_lattice_realization Computable.snd).eq (tensor_prime_condition.exists_complex_lattice_realization Computable.snd)) hR).finite_condition_congr fun _ _ _ _ => by simp

end

theorem exists_padic_parameter_automorphism :
    uniform_padic_predicate fun (a : ℕ × List (ℕ × ℕ)) p _ v =>
      Module.finrank ℚ_[p] (IntermediateField.adjoin ℚ_[p] {z | ∃ x ∈ a.2, z = v x.1}) ≤ a.1 ∧
      ∃ γ ∈ bou_100 (Set.range (algebraMap ℚ_[p] (PadicAlgCl p))), ∀ x ∈ a.2, γ (v x.1) = v x.2 := by
  have h1 := uniform_padic_predicate.uniform_padic_predicate_split (A := ℕ × List (ℕ × ℕ)) Computable.fst
    (R := fun a _ _ f v => f (v 0) = v 0 ^ a.1)
    (((tensor_prime_condition.exists_complex_lattice_realization (by fun_prop)).tensor_prime_condition_transform Computable.fst).eq
      ((tensor_prime_condition.exists_complex_lattice_realization (by fun_prop)).pow Computable.fst))
  have h2 := uniform_padic_predicate.uniform_padic_predicate_split (A := ℕ × List (ℕ × ℕ)) (n := fun a => a.1 + 1) (by fun_prop)
    (R := fun a _ _ f v => f (v 0) = 0 ∧ f (v 1) ≠ 0)
    ((((tensor_prime_condition.exists_complex_lattice_realization (by fun_prop)).tensor_prime_condition_transform (by fun_prop)).eq tensor_prime_condition.exists_bounded_local_ideal_expansion).eve_100
      (((tensor_prime_condition.exists_complex_lattice_realization (by fun_prop)).tensor_prime_condition_transform (by fun_prop)).eq tensor_prime_condition.exists_bounded_local_ideal_expansion).prime_power_window_not)
  have hn : Computable fun a : (ℕ × List (ℕ × ℕ)) × ℕ × ℕ => a.1.1 := val_166.exists_level_three_translate Computable.fst
  have h3 := uniform_padic_predicate.uniform_padic_predicate_split hn
    (R := fun a _ _ f v => f (v 0) = v (2 + a.2.1) ∧ f (v 1) = v (2 + a.2.2))
    ((((tensor_prime_condition.exists_complex_lattice_realization (val_166.add hn (Computable.const 0))).tensor_prime_condition_transform hn).eq
        (tensor_prime_condition.exists_complex_lattice_realization (val_166.add hn (val_166.add (Computable.const 2) (val_166.exists_level_three_translate Computable.snd))))).eve_100
      (((tensor_prime_condition.exists_complex_lattice_realization (val_166.add hn (Computable.const 1))).tensor_prime_condition_transform hn).eq
        (tensor_prime_condition.exists_complex_lattice_realization (val_166.add hn (val_166.add (Computable.const 2) (val_166.snd Computable.snd))))))
  refine ((h1.eve_100 (h2.prime_power_window_not.eve_100 (h3.uniform_padic_forall_list Computable.snd))).exists_padic_list_of_length (Computable.const 2)).finite_condition_congr
    fun a p _ v => ?_
  rw [IntegralClosure_1.exists_automorphism_iff_common_parameter a.2 (fun x => v x.1) (fun x => v x.2) a.1]
  constructor
  · rintro ⟨w, hw, h⟩
    exact ⟨cont_diff_at_complex_linear_apply w v 0, cont_diff_at_complex_linear_apply w v 1, by simpa only [iterated_transform_add hw] using h⟩
  · rintro ⟨θ, θ', h⟩
    exact ⟨[θ, θ'], rfl, by simp only [iterated_transform_add (w := [θ, θ']) (n := 2) rfl]; exact h⟩

theorem padic_degree_norm_locus :
    uniform_padic_predicate fun (a : ℕ × ℕ) p _ v =>
      (minpoly ℚ_[p] (v 0)).natDegree ≤ a.1 ∧ ‖v 0‖ < ‖(2 : PadicAlgCl p)‖ ^ a.2 := by
  have h1 := uniform_padic_predicate.uniform_padic_predicate_of_computable_1 (A := (ℕ × ℕ) × ℕ) Computable.snd
    (C := fun a p _ i c => c = 0 ∨ ¬ ∃ z : ℤ_[p], algebraMap ℚ_[p] (PadicAlgCl p) z =
      2 ^ (a.1.2 * (a.2 - i)) / c)
    (R := fun a _ _ f v => f (v 0) = v 0 ^ a.2)
    (((tensor_prime_condition.exists_complex_lattice_realization Computable.snd).eq tensor_prime_condition.exists_bounded_local_ideal_expansion).lattice_spanning_witness_of_partition
      (((tensor_prime_condition.period_uniformization_nat_cast 2).pow (val_166.mul (val_166.snd (val_166.exists_level_three_translate Computable.fst))
        (val_166.fg_adjoin_and_is_transcendence_basis (val_166.snd Computable.fst) Computable.snd))).hol_100 (tensor_prime_condition.exists_complex_lattice_realization Computable.snd)).padic_integrality_of_tensor_prime.prime_power_window_not)
    (((tensor_prime_condition.exists_complex_lattice_realization (val_166.add Computable.snd (Computable.const 0))).tensor_prime_condition_transform Computable.snd).eq
      ((tensor_prime_condition.exists_complex_lattice_realization (val_166.add Computable.snd (Computable.const 0))).pow Computable.snd))
  refine (h1.polynomial_pair_bounded_exists (n := fun a => a.1 + 1) (by fun_prop)).finite_condition_congr fun a p _ v => ?_
  rw [IntegralClosure_1.padic_degree_norm_iff_small_coeff_relation _ _ (pow_pos (norm_pos_iff.2 two_ne_zero) _)]
  simp only [IntegralClosure_1.padic_nondivisibility_iff_norm_lt, ← pow_mul]

theorem uniform_padic_predicate.exists_prime_list_encoding [Primcodable Alg_100] {e : MarkedSubalgebraFamily} (he : EffectiveForm_1 e) (h : uniform_padic_predicate P) :
    ComputablePred fun x : A × ℕ × List Alg_100 =>
      ∃ _ : Fact x.2.1.Prime, P x.1 x.2.1 fun i => e x.2.1 (x.2.2.getD i 0) := by
  obtain ⟨φ, hφ, h⟩ := h
  refine (val_166.comp_pow_eq_pow_comp he.sat (g := fun x : A × ℕ × List Alg_100 => ((x.2.1, (φ x.1).exists_bounded_projection_code), x.2.2))
    (((val_166.exists_level_three_translate Computable.snd).pair (hφ.comp Computable.fst)).pair (val_166.snd Computable.snd))).of_eq
    fun x => ⟨?_, ?_⟩
  · rintro ⟨hp, ψ, e, hs⟩
    exact ⟨hp, (h _ _ _).2 (FormalPointLift.binary_encoding_inj_on e ▸ hs)⟩
  · rintro ⟨hp, hs⟩
    exact ⟨hp, _, rfl, (h _ _ _).1 hs⟩

end ind_102
