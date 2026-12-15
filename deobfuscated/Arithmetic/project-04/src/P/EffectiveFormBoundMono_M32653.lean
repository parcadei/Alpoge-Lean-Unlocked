module

public import P.EtaleCoordinateChart_M09024

@[expose] public section

noncomputable section

namespace w_arith.V.SchemeSetting_1.DedekindValuations

open w_arith.V.SchemeSetting_1 MvPolynomial NumberField Module w_arith.V.EffectiveForm_1 AbcStatement_1

theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P)
    (hg : g ≤ g') : Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem exceptional_mono_1 {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F}
    (h : Exceptional_1 e t) (he : e ≤ e') : Exceptional_1 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, effective_form_bound_mono hb he, hz⟩

theorem alg_111 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : Alg_102 g y x) (hg : g ≤ g') : Alg_102 g' y x :=
  exceptional_mono_1 h hg

theorem bounded_of_variable_or_constant {σ : Type} (g : ℕ) : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_one]; exact Nat.zero_le _, ?_⟩
  classical
  rw [show (1 : MvPolynomial σ ℤ).support = {0} from support_one]
  simpa using Nat.one_le_two_pow

theorem sum_nat_abs_coeff_rename {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) :
    ∑ a ∈ (rename f P).support, ((rename f P).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  classical
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ hab =>
    Finsupp.mapDomain_injective hf hab]
  exact Finset.sum_congr rfl fun a _ => by rw [coeff_rename_mapDomain f hf]

theorem alg_of_size_comp_equiv {τ τ' K : Type} [CommRing K] (e : τ' ≃ τ) {y : τ → K}
    {x : K} {g : ℕ} (h : Alg_102 g y x) : Alg_102 g (y ∘ e) x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  have hinj : Function.Injective (Option.map e.symm) := Option.map_injective e.symm.injective
  refine ⟨rename (Option.map e.symm) H, fun h0 => hH (rename_injective _ hinj (by simpa using h0)),
    ⟨(totalDegree_rename_le _ _).trans hb.1, (sum_nat_abs_coeff_rename hinj H).le.trans hb.2⟩, ?_⟩
  rw [aeval_rename]
  convert hz using 3
  funext o
  cases o <;> simp

theorem coeff_sum_mul_variable {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    ∑ a ∈ (P * X i).support, ((P * X i).coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs := by
  rw [support_mul_X, Finset.sum_map]
  exact Finset.sum_congr rfl fun a _ => by simp [coeff_mul_X]

theorem sum_abs_coeff_mul_prod_x {σ : Type} (P : MvPolynomial σ ℤ) {n : ℕ} (j : Fin n → σ)
    (s : Finset (Fin n)) :
    ∑ a ∈ (P * ∏ l ∈ s, X (j l)).support, ((P * ∏ l ∈ s, X (j l)).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, show P * (X (j a) * ∏ l ∈ s, X (j l)) =
      (P * ∏ l ∈ s, X (j l)) * X (j a) by ring, coeff_sum_mul_variable, ih]

theorem sum_abs_coeff_mul_prod_x_pow {σ : Type} (P : MvPolynomial σ ℤ) {n : ℕ}
    (j : Fin n → σ) (m : ℕ) :
    ∑ a ∈ (P * (∏ l, X (j l)) ^ m).support, ((P * (∏ l, X (j l)) ^ m).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, sum_abs_coeff_mul_prod_x, ih]

theorem total_degree_presentation_le {σ : Type} {n : ℕ} (j : Fin n → σ) (s : Finset (Fin n)) :
    (∏ l ∈ s, (X (j l) : MvPolynomial σ ℤ)).totalDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    omega

theorem bounded_mul_variable_product {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P)
    {n : ℕ} (j : Fin n → σ) (m : ℕ) : Bounded_1 (g + m * n) (P * (∏ l, X (j l)) ^ m) := by
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add h.1 ((totalDegree_pow _ _).trans ?_)), ?_⟩
  · have := total_degree_presentation_le j Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact Nat.mul_le_mul_left m this
  · rw [sum_abs_coeff_mul_prod_x_pow]
    exact h.2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))

theorem prime_power_window_bounds_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have h2 := hG.2 b
  omega

theorem add_le_prime_window {G : ℕ → ℕ} (hG : Num_100 G) {a b c : ℕ} (ha : a ≤ c) (hb : b ≤ c) :
    a + b ≤ G c := by
  have h1 : (c + 2) ^ 2 ≤ (c + 2) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := hG.2 c
  have h3 : 2 * c ≤ (c + 2) ^ 2 := by nlinarith
  omega

theorem mul_le_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) {a b c : ℕ} (ha : a ≤ c) (hb : b ≤ c) :
    a * b ≤ G c := by
  have h1 : (c + 2) ^ 2 ≤ (c + 2) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := hG.2 c
  have h3 : a * b ≤ (c + 2) ^ 2 := by
    calc a * b ≤ c * c := Nat.mul_le_mul ha hb
      _ ≤ (c + 2) ^ 2 := by nlinarith
  omega

theorem maj_100 {G : ℕ → ℕ} (hG : Num_100 G) {i j b b' : ℕ} (hij : i ≤ j)
    (hb : b ≤ b') : G^[i] b ≤ G^[j] b' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hd : ∀ c, c ≤ G^[d] c := by
    intro c
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      rw [Function.iterate_succ_apply']
      exact (ih (Nat.le_add_right _ _)).trans (prime_power_window_bounds_1 hG _)
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) (hb.trans (hd b'))

abbrev coordinate_index_type {ι K : Type} [Zero K] (w : ι → K) : Type := {i // w i ≠ 0}

def exists_embedding_tensor_retraction {ι K L : Type} [Fintype ι] [Zero K] [One L] (w : ι → K) (w' : ι → L) :
    Fin (Nat.card (coordinate_index_type w) + 1) → L :=
  Fin.cons 1 fun j => w' ((Finite.equivFin (coordinate_index_type w)).symm j).1

def nonzero_coordinate_index {ι K : Type} [Fintype ι] [Zero K] (w : ι → K) (i : ι) (h : w i ≠ 0) :
    Fin (Nat.card (coordinate_index_type w) + 1) :=
  ((Finite.equivFin (coordinate_index_type w)) ⟨i, h⟩).succ

theorem tensor_retraction_apply {ι K L : Type} [Fintype ι] [Zero K] [One L] (w : ι → K) (w' : ι → L)
    (i : ι) (h : w i ≠ 0) : exists_embedding_tensor_retraction w w' (nonzero_coordinate_index w i h) = w' i := by
  simp only [exists_embedding_tensor_retraction, nonzero_coordinate_index, Fin.cons_succ, Equiv.symm_apply_apply]

theorem diagonal_retraction_ne_zero {ι K : Type} [Fintype ι] [Field K] (w : ι → K) (j) :
    exists_embedding_tensor_retraction w w j ≠ 0 := by
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [exists_embedding_tensor_retraction]
  · simp only [exists_embedding_tensor_retraction, Fin.cons_succ]
    exact ((Finite.equivFin (coordinate_index_type w)).symm j).2

theorem gen_diagonal_pair {ι K : Type} [Fintype ι] [Field K] [CharZero K] (w : ι → K) :
    gen (exists_embedding_tensor_retraction w w) = gen w := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [exists_embedding_tensor_retraction, Fin.cons_zero]
      exact (IntermediateField.adjoin ℚ (Set.range w)).one_mem
    · simp only [exists_embedding_tensor_retraction, Fin.cons_succ]
      exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    by_cases h : w i = 0
    · rw [h]
      exact zero_mem _
    · rw [← tensor_retraction_apply w w i h]
      exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩

def pair_of_derivation_basis {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] (w : ι → K)
    (hw : gen w = ⊤) {n : ℕ} (aev_100 : Basis (Fin n) K (Derivation ℚ K K)) : Pair where
  K := K
  M := Nat.card (coordinate_index_type w)
  x := exists_embedding_tensor_retraction w w
  x_zero := Fin.cons_zero _ _
  x_ne := diagonal_retraction_ne_zero w
  integral_comparison_eq := (gen_diagonal_pair w).trans hw
  n := n
  aev_100 := aev_100
  r := 1
  g := fun _ => 1
  deg := fun _ => 0
  homogeneous := fun _ => isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

theorem derivation_basis_size_le_card {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] (w : ι → K)
    (hw : gen w = ⊤) {n : ℕ} (aev_100 : Basis (Fin n) K (Derivation ℚ K K)) :
    (pair_of_derivation_basis w hw aev_100).M ≤ Fintype.card ι :=
  (Finite.card_subtype_le _).trans (Nat.card_eq_fintype_card).le

theorem derivation_basis_height_bound {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι]
    (w : ι → K) (hw : gen w = ⊤) {n : ℕ} (aev_100 : Basis (Fin n) K (Derivation ℚ K K)) {F : Type}
    [Field F] [NumberField F] (y : Fin ((pair_of_derivation_basis w hw aev_100).M + 1) → F) :
    (pair_of_derivation_basis w hw aev_100).projective_height_1 y = 0 := by
  unfold Pair.projective_height_1
  have h : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F), ¬ (∀ j, ∃ b,
      v.valuation F (aeval y ((pair_of_derivation_basis w hw aev_100).g j)) <
        v.valuation F (y b) ^ (pair_of_derivation_basis w hw aev_100).deg j) := by
    intro v wed_100
    obtain ⟨b, hb⟩ := wed_100 ⟨0, by simp [pair_of_derivation_basis]⟩
    have h1 : aeval y ((pair_of_derivation_basis w hw aev_100).g ⟨0, by simp [pair_of_derivation_basis]⟩) = 1 := map_one _
    rw [h1, map_one] at hb
    simp [pair_of_derivation_basis] at hb
  rw [finsum_eq_zero_of_forall_eq_zero fun v => ?_, zero_div]
  have : IsEmpty _ := ⟨h v⟩
  exact finsum_of_isEmpty _

theorem specialises_diagonal_pair {ι K F : Type} [Fintype ι] [Field K] [Field F] {w : ι → K}
    {w' : ι → F} (h : Specialises_1 w w') : Specialises_1 (exists_embedding_tensor_retraction w w) (exists_embedding_tensor_retraction w w') := by
  intro f hf
  have key : ∀ {R : Type} [CommRing R] (v : ι → R), exists_embedding_tensor_retraction w v =
      fun j => aeval v ((Fin.cons 1 fun j => X ((Finite.equivFin (coordinate_index_type w)).symm j).1 :
        Fin (Nat.card (coordinate_index_type w) + 1) → MvPolynomial ι ℤ) j) := by
    intro R _ v
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [exists_embedding_tensor_retraction]
  rw [key] at hf ⊢
  rw [← aeval_bind₁] at hf ⊢
  exact h _ hf

theorem log_height_le_pair_height {ι K F κ : Type} [Fintype ι] [Finite κ] [Field K] [Field F]
    [NumberField F] (w : ι → K) (w' : ι → F) (v : κ → F)
    (wed_100 : ∀ l, v l ≠ 0 → ∃ i, ∃ _ : w i ≠ 0, v l = w' i) :
    Height.logHeight v ≤ Height.logHeight (exists_embedding_tensor_retraction w w') := by
  rw [Height.logHeight_eq_logHeight_restrict_support v]
  have hc : ∀ l : Function.support v, ∃ j, v l.1 = exists_embedding_tensor_retraction w w' j := by
    intro l
    obtain ⟨i, hi, e⟩ := wed_100 l.1 l.2
    exact ⟨nonzero_coordinate_index w i hi, by rw [tensor_retraction_apply, e]⟩
  choose f hf using hc
  have hvf : (fun l : Function.support v => v l.1) = exists_embedding_tensor_retraction w w' ∘ f := funext hf
  rw [hvf]
  exact Height.logHeight_comp_le f _

theorem coordinate_eq_zero_iff_mem {k : Type} [Field k] (V : HomogeneousPrimeIdeal k) (i : Fin (V.M + 1)) :
    V.exists_geometric_bound_of_generators i = 0 ↔ X i ∈ V.ideal := by
  rw [HomogeneousPrimeIdeal.exists_geometric_bound_of_generators, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem gen_minor_coordinates_eq_top {k : Type} [Field k] [NumberField k] (V : HomogeneousPrimeIdeal k) (θ : k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) :
    gen (derivation_minor_term V θ hb) = ⊤ := by
  set w := derivation_minor_term V θ hb with hw
  have hb' : V.exists_geometric_bound_of_generators b ≠ 0 := fun h => hb ((coordinate_eq_zero_iff_mem V b).1 h)
  have hk : ∀ c : k, algebraMap k V.coordinate_field_of_two_families c ∈ gen w := by
    intro c
    have hle : IntermediateField.adjoin ℚ {θ} ≤
        (gen w).comap (algebraMap k V.coordinate_field_of_two_families).toRatAlgHom := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact IntermediateField.subset_adjoin ℚ _ ⟨none, rfl⟩
    rw [hθ] at hle
    exact hle IntermediateField.mem_top
  let ProjectiveBoxChart : IntermediateField k V.coordinate_field_of_two_families := (gen w).toSubfield.toIntermediateField hk
  have hle : V.coordinate_field_of_two_families ≤ ProjectiveBoxChart.map V.coordinate_field_of_two_families.val := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro y ⟨i, j, hj, rfl⟩
    have hj' : V.exists_geometric_bound_of_generators j ≠ 0 := fun h => hj ((coordinate_eq_zero_iff_mem V j).1 h)
    refine ⟨w (some i) / w (some j), ?_, ?_⟩
    · change _ ∈ gen w
      exact div_mem (IntermediateField.subset_adjoin ℚ _ ⟨some i, rfl⟩)
        (IntermediateField.subset_adjoin ℚ _ ⟨some j, rfl⟩)
    · change ((w (some i) / w (some j) : V.coordinate_field_of_two_families) : V.bombieri_lang_data) = _
      rw [IntermediateField.coe_div]
      change V.exists_geometric_bound_of_generators i / V.exists_geometric_bound_of_generators b / (V.exists_geometric_bound_of_generators j / V.exists_geometric_bound_of_generators b) = V.exists_geometric_bound_of_generators i / V.exists_geometric_bound_of_generators j
      field_simp
  rw [eq_top_iff]
  intro a _
  obtain ⟨a', ha', he⟩ := hle a.2
  have : a' = a := Subtype.ext he
  rw [← this]
  exact ha'

theorem minor_coordinate_eq_zero_iff {k : Type} [Field k] (V : HomogeneousPrimeIdeal k) (θ : k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) (i : Fin (V.M + 1)) :
    derivation_minor_term V θ hb (some i) = 0 ↔ X i ∈ V.ideal := by
  have hb' : V.exists_geometric_bound_of_generators b ≠ 0 := fun h => hb ((coordinate_eq_zero_iff_mem V b).1 h)
  have key : ((derivation_minor_term V θ hb (some i) : V.coordinate_field_of_two_families) : V.bombieri_lang_data) =
      V.exists_geometric_bound_of_generators i / V.exists_geometric_bound_of_generators b := rfl
  rw [← coordinate_eq_zero_iff_mem V i, ← ZeroMemClass.coe_eq_zero, key, div_eq_zero_iff, or_iff_left hb']

theorem map_polynomial_substitution {σ S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) (g : σ → S)
    (p : MvPolynomial σ ℤ) : φ (aeval g p) = aeval (fun i => φ (g i)) p := by
  rw [map_aeval, RingHom.ext_int (φ.comp (algebraMap ℤ S)) (algebraMap ℤ T)]
  rfl

section Evaluation

variable {k : Type} [Field k] (V : HomogeneousPrimeIdeal k)

noncomputable def polynomial_coordinate_hom : MvPolynomial (Fin (V.M + 1)) k →+* V.bombieri_lang_data :=
  (algebraMap (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.bombieri_lang_data).comp
    (Ideal.Quotient.mk V.ideal)

theorem coordinate_hom_eq_zero_iff (P : MvPolynomial (Fin (V.M + 1)) k) :
    polynomial_coordinate_hom V P = 0 ↔ P ∈ V.ideal := by
  rw [polynomial_coordinate_hom, RingHom.comp_apply,
    map_eq_zero_iff _ (IsFractionRing.injective _ V.bombieri_lang_data), Ideal.Quotient.eq_zero_iff_mem]

theorem polynomial_coordinate_hom_const (c : k) : polynomial_coordinate_hom V (C c) = algebraMap k V.bombieri_lang_data c := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.bombieri_lang_data,
    ← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq]
  rfl

variable {F : Type} [Field F] [Algebra k F]

theorem coordinate_hom_ne_zero {x : Fin (V.M + 1) → F} (hx : V.DifferentialGenericPoint x)
    {Q : MvPolynomial (Fin (V.M + 1)) k} (hQ : aeval x Q ≠ 0) : polynomial_coordinate_hom V Q ≠ 0 :=
  fun h => hQ (hx.2 Q ((coordinate_hom_eq_zero_iff V Q).1 h))

theorem aeval_div_eq_of_coordinate_eq {x : Fin (V.M + 1) → F} (hx : V.DifferentialGenericPoint x)
    {P Q P' Q' : MvPolynomial (Fin (V.M + 1)) k} (hQ : aeval x Q ≠ 0) (hQ' : aeval x Q' ≠ 0)
    (h : polynomial_coordinate_hom V P / polynomial_coordinate_hom V Q = polynomial_coordinate_hom V P' / polynomial_coordinate_hom V Q') :
    aeval x P / aeval x Q = aeval x P' / aeval x Q' := by
  rw [div_eq_div_iff (coordinate_hom_ne_zero V hx hQ) (coordinate_hom_ne_zero V hx hQ'), ← map_mul,
    ← map_mul, ← sub_eq_zero, ← map_sub, coordinate_hom_eq_zero_iff] at h
  rw [div_eq_div_iff hQ hQ', ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
  exact hx.2 _ h

noncomputable def generic_point_subring (x : Fin (V.M + 1) → F) (hx : V.DifferentialGenericPoint x) :
    Subring V.bombieri_lang_data where
  carrier := {f | ∃ P Q : MvPolynomial (Fin (V.M + 1)) k, aeval x Q ≠ 0 ∧
    f = polynomial_coordinate_hom V P / polynomial_coordinate_hom V Q}
  one_mem' := ⟨1, 1, by simp, by simp⟩
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    exact ⟨P * P', Q * Q', by rw [map_mul]; exact mul_ne_zero hQ hQ',
      by rw [map_mul, map_mul, mul_div_mul_comm]⟩
  add_mem' := by
    rintro _ _ ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    refine ⟨P * Q' + Q * P', Q * Q', by rw [map_mul]; exact mul_ne_zero hQ hQ', ?_⟩
    rw [div_add_div _ _ (coordinate_hom_ne_zero V hx hQ) (coordinate_hom_ne_zero V hx hQ')]
    simp only [map_add, map_mul]
  neg_mem' := by
    rintro _ ⟨P, Q, hQ, rfl⟩
    exact ⟨-P, Q, hQ, by rw [map_neg, neg_div]⟩

noncomputable def eval_section_at_point (x : Fin (V.M + 1) → F) (f : V.bombieri_lang_data) : F := by
  classical
  exact if h : ∃ P Q : MvPolynomial (Fin (V.M + 1)) k, aeval x Q ≠ 0 ∧
      f = polynomial_coordinate_hom V P / polynomial_coordinate_hom V Q then
    aeval x h.choose / aeval x h.choose_spec.choose else 0

theorem evaluate_coordinate_quotient {x : Fin (V.M + 1) → F} (hx : V.DifferentialGenericPoint x)
    {P Q : MvPolynomial (Fin (V.M + 1)) k} (hQ : aeval x Q ≠ 0) :
    eval_section_at_point V x (polynomial_coordinate_hom V P / polynomial_coordinate_hom V Q) = aeval x P / aeval x Q := by
  have h : ∃ P' Q' : MvPolynomial (Fin (V.M + 1)) k, aeval x Q' ≠ 0 ∧
      polynomial_coordinate_hom V P / polynomial_coordinate_hom V Q = polynomial_coordinate_hom V P' / polynomial_coordinate_hom V Q' := ⟨P, Q, hQ, rfl⟩
  unfold eval_section_at_point
  split_ifs with h'
  · exact aeval_div_eq_of_coordinate_eq V hx h'.choose_spec.choose_spec.1 hQ h'.choose_spec.choose_spec.2.symm
  · exact absurd h h'

noncomputable def eval_nested_mv_polynomial (x : Fin (V.M + 1) → F) (hx : V.DifferentialGenericPoint x) :
    generic_point_subring V x hx →+* F where
  toFun f := eval_section_at_point V x f
  map_one' := by
    have h := evaluate_coordinate_quotient V hx (P := 1) (Q := 1) (by simp)
    simpa using h
  map_zero' := by
    have h := evaluate_coordinate_quotient V hx (P := 0) (Q := 1) (by simp)
    simpa using h
  map_mul' := by
    rintro ⟨_, P, Q, hQ, rfl⟩ ⟨_, P', Q', hQ', rfl⟩
    have h_loc_969 : aeval x (Q * Q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hQ'
    change eval_section_at_point V x (polynomial_coordinate_hom V P / polynomial_coordinate_hom V Q * (polynomial_coordinate_hom V P' / polynomial_coordinate_hom V Q'))
      = eval_section_at_point V x (polynomial_coordinate_hom V P / polynomial_coordinate_hom V Q) *
        eval_section_at_point V x (polynomial_coordinate_hom V P' / polynomial_coordinate_hom V Q')
    rw [← mul_div_mul_comm, ← map_mul, ← map_mul, evaluate_coordinate_quotient V hx h_loc_969, evaluate_coordinate_quotient V hx hQ,
      evaluate_coordinate_quotient V hx hQ', map_mul, map_mul, mul_div_mul_comm]
  map_add' := by
    rintro ⟨_, P, Q, hQ, rfl⟩ ⟨_, P', Q', hQ', rfl⟩
    have h_loc_969 : aeval x (Q * Q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hQ'
    change eval_section_at_point V x (polynomial_coordinate_hom V P / polynomial_coordinate_hom V Q + polynomial_coordinate_hom V P' / polynomial_coordinate_hom V Q')
      = eval_section_at_point V x (polynomial_coordinate_hom V P / polynomial_coordinate_hom V Q) +
        eval_section_at_point V x (polynomial_coordinate_hom V P' / polynomial_coordinate_hom V Q')
    rw [div_add_div _ _ (coordinate_hom_ne_zero V hx hQ) (coordinate_hom_ne_zero V hx hQ'), ← map_mul,
      ← map_mul, ← map_mul, ← map_add, evaluate_coordinate_quotient V hx h_loc_969, evaluate_coordinate_quotient V hx hQ,
      evaluate_coordinate_quotient V hx hQ', div_add_div _ _ hQ hQ', map_add, map_mul, map_mul, map_mul]

theorem eval_coordinate_fraction {x : Fin (V.M + 1) → F} (hx : V.DifferentialGenericPoint x)
    (P Q : MvPolynomial (Fin (V.M + 1)) k) (hQ : aeval x Q ≠ 0) :
    eval_nested_mv_polynomial V x hx ⟨polynomial_coordinate_hom V P / polynomial_coordinate_hom V Q, P, Q, hQ, rfl⟩ = aeval x P / aeval x Q :=
  evaluate_coordinate_quotient V hx hQ

end Evaluation

theorem specialises_minor_coordinates {k : Type} [Field k] (V : HomogeneousPrimeIdeal k) (θ : k)
    {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) {F : Type} [Field F] [Algebra k F]
    (x : Fin (V.M + 1) → F) (hx : V.DifferentialGenericPoint x) (hxb : x b ≠ 0) :
    Specialises_1 (derivation_minor_term V θ hb) (fun o => o.elim (algebraMap k F θ) fun i => x i / x b) := by
  intro f hf
  have h1 : aeval x (1 : MvPolynomial (Fin (V.M + 1)) k) ≠ 0 := by simp
  have h_le_6741 : aeval x (X b : MvPolynomial (Fin (V.M + 1)) k) ≠ 0 := by simpa using hxb
  let z : Option (Fin (V.M + 1)) → generic_point_subring V x hx := fun o => o.elim
    ⟨polynomial_coordinate_hom V (C θ) / polynomial_coordinate_hom V 1, C θ, 1, h1, rfl⟩
    fun i => ⟨polynomial_coordinate_hom V (X i) / polynomial_coordinate_hom V (X b), X i, X b, h_le_6741, rfl⟩
  have hz : ∀ o, (generic_point_subring V x hx).subtype (z o) =
      (V.coordinate_field_of_two_families.val : V.coordinate_field_of_two_families →+* V.bombieri_lang_data) (derivation_minor_term V θ hb o) := by
    rintro (_ | i)
    · change polynomial_coordinate_hom V (C θ) / polynomial_coordinate_hom V 1 = _
      rw [polynomial_coordinate_hom_const, map_one, div_one]
      rfl
    · rfl
  have exi_115 : ∀ o, eval_nested_mv_polynomial V x hx (z o) = o.elim (algebraMap k F θ) fun i => x i / x b := by
    rintro (_ | i)
    · change eval_nested_mv_polynomial V x hx ⟨polynomial_coordinate_hom V (C θ) / polynomial_coordinate_hom V 1, C θ, 1, h1, rfl⟩ = _
      rw [eval_coordinate_fraction V hx _ _ h1]
      simp
    · change eval_nested_mv_polynomial V x hx ⟨polynomial_coordinate_hom V (X i) / polynomial_coordinate_hom V (X b), X i, X b, h_le_6741, rfl⟩ = _
      rw [eval_coordinate_fraction V hx _ _ h_le_6741]
      simp
  have h2 := map_polynomial_substitution (V.coordinate_field_of_two_families.val : V.coordinate_field_of_two_families →+* V.bombieri_lang_data)
    (derivation_minor_term V θ hb) f
  have h3 := map_polynomial_substitution (generic_point_subring V x hx).subtype z f
  rw [show (fun i => (generic_point_subring V x hx).subtype (z i)) =
    fun i => (V.coordinate_field_of_two_families.val : V.coordinate_field_of_two_families →+* V.bombieri_lang_data) (derivation_minor_term V θ hb i) from
      funext hz, ← h2, hf, map_zero] at h3
  have house_zero_2 : aeval z f = 0 := Subtype.ext h3
  have spe_100 := map_polynomial_substitution (eval_nested_mv_polynomial V x hx) z f
  rw [house_zero_2, map_zero] at spe_100
  rw [show (fun o : Option (Fin (V.M + 1)) => o.elim (algebraMap k F θ) fun i => x i / x b) =
    fun i => eval_nested_mv_polynomial V x hx (z i) from funext fun o => (exi_115 o).symm]
  exact spe_100.symm


end w_arith.V.SchemeSetting_1.DedekindValuations
