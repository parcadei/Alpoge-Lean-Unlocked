module

public import P.DualNumberValuationCondition_M86713

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2.ProductCoefficients
open Finset

theorem ne_zero_of_mem_unit_chart {Ω : Type} [Field Ω] {O : ValuationSubring Ω} {N : ℕ}
    (𝒲 : ValuationUnitChart O N) {y : Ω} (h : y ∈ 𝒲.H) : y ≠ 0 :=
  fun h0 => 𝒲.ne_zero (h0 ▸ h)

theorem coeff_prod_linear_eq_univariate {Ω : Type} [Field Ω] {n : ℕ} (F : Fin n → Ω) (α : Fin 1 →₀ ℕ) :
    (∏ l, (1 - ∑ j : Fin 1, MvPolynomial.X j * MvPolynomial.C (F l)) :
      MvPolynomial (Fin 1) Ω).coeff α =
      (∏ l, (1 - Polynomial.X * Polynomial.C (F l))).coeff (α 0) := by
  set P : MvPolynomial (Fin 1) Ω :=
    ∏ l, (1 - ∑ j : Fin 1, MvPolynomial.X j * MvPolynomial.C (F l)) with h_loc_20177
  have hC : ∀ r : Ω, MvPolynomial.finSuccEquiv Ω 0 (MvPolynomial.C r) =
      Polynomial.C (MvPolynomial.C r) := fun r => by simp [MvPolynomial.finSuccEquiv_apply]
  have hg : (MvPolynomial.finSuccEquiv Ω 0 P).map MvPolynomial.constantCoeff =
      ∏ l, (1 - Polynomial.X * Polynomial.C (F l)) := by
    simp [h_loc_20177, hC, Polynomial.map_prod, MvPolynomial.finSuccEquiv_X_zero]
  have hα : α = Finsupp.cons (α 0) 0 := by
    refine Finsupp.ext fun j => ?_
    rw [Fin.fin_one_eq_zero j, Finsupp.cons_zero]
  rw [← hg, Polynomial.coeff_map, MvPolynomial.constantCoeff_eq,
    MvPolynomial.finSuccEquiv_coeff_coeff, ← hα]

theorem log_deriv_mul {Ω : Type} [Field Ω] [CharZero Ω] (D : Derivation ℚ Ω Ω) {y y' : Ω}
    (hy : y ≠ 0) (hy' : y' ≠ 0) : D (y * y') / (y * y') = D y / y + D y' / y' := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, div_add_div _ _ hy hy']
  congr 1
  ring

theorem dual_number_fst_prod {R ι : Type} [CommRing R] (s : Finset ι) (f : ι → DualNumber R) :
    (∏ i ∈ s, f i).fst = ∏ i ∈ s, (f i).fst :=
  map_prod (TrivSqZeroExt.fstHom R R R) f s

section Dual

variable {Ω : Type} [Field Ω] [CharZero Ω] {O : ValuationSubring Ω} {N : ℕ}
  {R : Type} [CommRing R] (ρ : O →+* R) (χ : Ω →*₀ R) (𝒲 : ValuationUnitChart O N)
  (D : Derivation ℚ Ω Ω)

open Classical in
def prime_local_projector (y : Ω) : R := if h : y ∈ O then ρ ⟨y, h⟩ else 0

def local_derivation_defect (y : Ω) : Ω := D y / y - 𝒲.ch y

def valuation_point_condition (y : Ω) : Prop := y = 0 ∨ y ∈ 𝒲.H ∧ D y / y ∈ O

def derivation_square_zero_lift (y : Ω) : DualNumber R :=
  TrivSqZeroExt.inl (χ y) + TrivSqZeroExt.inr (χ y * prime_local_projector ρ (local_derivation_defect 𝒲 D y))

omit [CharZero Ω] in
theorem local_projector_apply {y : Ω} (h : y ∈ O) : prime_local_projector ρ y = ρ ⟨y, h⟩ := by simp [prime_local_projector, h]

omit [CharZero Ω] in
theorem projector_add {y y' : Ω} (hy : y ∈ O) (hy' : y' ∈ O) :
    prime_local_projector ρ (y + y') = prime_local_projector ρ y + prime_local_projector ρ y' := by
  rw [local_projector_apply ρ hy, local_projector_apply ρ hy', local_projector_apply ρ (add_mem hy hy'),
    ← map_add]
  rfl

omit [CharZero Ω] in
theorem prime_local_projector_sum {ι : Type} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, f i ∈ O) :
    prime_local_projector ρ (∑ i ∈ s, f i) = ∑ i ∈ s, prime_local_projector ρ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, local_projector_apply ρ O.zero_mem]; exact map_zero ρ
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, projector_add ρ (h a (mem_insert_self a s))
      (sum_mem fun i hi => h i (mem_insert_of_mem hi)), ih fun i hi => h i (mem_insert_of_mem hi)]

omit [CharZero Ω] in
theorem local_projector_eq_zero_iff (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {y : Ω}
    (h : y ∈ O) : prime_local_projector ρ y = 0 ↔ O.valuation y < 1 := by
  rw [local_projector_apply ρ h, hρ]

theorem local_derivation_defect_mem {y : Ω} (hy : y ∈ 𝒲.H) (hD : D y / y ∈ O) : local_derivation_defect 𝒲 D y ∈ O :=
  sub_mem hD (𝒲.integral y hy)

theorem valuation_point_one : valuation_point_condition 𝒲 D 1 :=
  Or.inr ⟨(𝒲.unit 1 (map_one _)).1, by simp⟩

theorem valuation_point_mul {y y' : Ω} (hy : valuation_point_condition 𝒲 D y)
    (hy' : valuation_point_condition 𝒲 D y') : valuation_point_condition 𝒲 D (y * y') := by
  rcases hy with rfl | ⟨h_loc_3987, h_mem_1530⟩
  · exact Or.inl (zero_mul _)
  rcases hy' with rfl | ⟨h_arg_6003, h_mem_1167⟩
  · exact Or.inl (mul_zero _)
  refine Or.inr ⟨(𝒲.mul y h_loc_3987 y' h_arg_6003).1, ?_⟩
  rw [log_deriv_mul D (ne_zero_of_mem_unit_chart 𝒲 h_loc_3987) (ne_zero_of_mem_unit_chart 𝒲 h_arg_6003)]
  exact add_mem h_mem_1530 h_mem_1167

@[simp] theorem square_zero_lift_first_component (y : Ω) : (derivation_square_zero_lift ρ χ 𝒲 D y).fst = χ y := by simp [derivation_square_zero_lift]

@[simp] theorem projector_snd_eq_character_mul (y : Ω) :
    (derivation_square_zero_lift ρ χ 𝒲 D y).snd = χ y * prime_local_projector ρ (local_derivation_defect 𝒲 D y) := by simp [derivation_square_zero_lift]

theorem square_zero_lift_zero : derivation_square_zero_lift ρ χ 𝒲 D 0 = 0 :=
  TrivSqZeroExt.ext (by simp) (by simp)

theorem square_zero_lift_one (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) :
    derivation_square_zero_lift ρ χ 𝒲 D 1 = 1 := by
  have hu := 𝒲.unit 1 (map_one _)
  have hm : local_derivation_defect 𝒲 D 1 = -𝒲.ch 1 := by simp [local_derivation_defect]
  have hO : -𝒲.ch 1 ∈ O := neg_mem (𝒲.integral 1 hu.1)
  refine TrivSqZeroExt.ext (by simp) ?_
  rw [projector_snd_eq_character_mul, hm, (local_projector_eq_zero_iff ρ hρ hO).2 (by rw [Valuation.map_neg]; exact hu.2),
    mul_zero, TrivSqZeroExt.snd_one]

theorem square_zero_lift_mul (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {y y' : Ω}
    (hy : valuation_point_condition 𝒲 D y) (hy' : valuation_point_condition 𝒲 D y') :
    derivation_square_zero_lift ρ χ 𝒲 D (y * y') = derivation_square_zero_lift ρ χ 𝒲 D y * derivation_square_zero_lift ρ χ 𝒲 D y' := by
  rcases hy with rfl | ⟨h_loc_3987, h_mem_1530⟩
  · rw [zero_mul, square_zero_lift_zero, zero_mul]
  rcases hy' with rfl | ⟨h_arg_6003, h_mem_1167⟩
  · rw [mul_zero, square_zero_lift_zero, mul_zero]
  obtain ⟨hH, hκ⟩ := 𝒲.mul y h_loc_3987 y' h_arg_6003
  have hl := log_deriv_mul D (ne_zero_of_mem_unit_chart 𝒲 h_loc_3987) (ne_zero_of_mem_unit_chart 𝒲 h_arg_6003)
  have h_mem_1010 : 𝒲.ch (y * y') - 𝒲.ch y - 𝒲.ch y' ∈ O := (O.valuation_le_one_iff _).1 hκ.le
  have hd : local_derivation_defect 𝒲 D (y * y') + (𝒲.ch (y * y') - 𝒲.ch y - 𝒲.ch y') =
      local_derivation_defect 𝒲 D y + local_derivation_defect 𝒲 D y' := by
    simp only [local_derivation_defect, hl]; ring
  have h1 : local_derivation_defect 𝒲 D (y * y') ∈ O := local_derivation_defect_mem 𝒲 D hH (by rw [hl]; exact add_mem h_mem_1530 h_mem_1167)
  have hres := congrArg (prime_local_projector ρ) hd
  rw [projector_add ρ h1 h_mem_1010, (local_projector_eq_zero_iff ρ hρ h_mem_1010).2 hκ, add_zero,
    projector_add ρ (local_derivation_defect_mem 𝒲 D h_loc_3987 h_mem_1530) (local_derivation_defect_mem 𝒲 D h_arg_6003 h_mem_1167)] at hres
  refine TrivSqZeroExt.ext (by simp) ?_
  rw [DualNumber.snd_mul, projector_snd_eq_character_mul, projector_snd_eq_character_mul, projector_snd_eq_character_mul, square_zero_lift_first_component, square_zero_lift_first_component, hres,
    map_mul]
  ring

theorem square_zero_lift_prod (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {ι : Type}
    (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, valuation_point_condition 𝒲 D (f i)) :
    valuation_point_condition 𝒲 D (∏ i ∈ s, f i) ∧
      derivation_square_zero_lift ρ χ 𝒲 D (∏ i ∈ s, f i) = ∏ i ∈ s, derivation_square_zero_lift ρ χ 𝒲 D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨valuation_point_one 𝒲 D, by rw [prod_empty, prod_empty, square_zero_lift_one ρ χ 𝒲 D hρ]⟩
  | @insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hf i (mem_insert_of_mem hi)
    have ha' := hf a (mem_insert_self a s)
    rw [prod_insert ha, prod_insert ha, square_zero_lift_mul ρ χ 𝒲 D hρ ha' h1, h2]
    exact ⟨valuation_point_mul 𝒲 D ha' h1, rfl⟩

theorem square_zero_lift_pow (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {y : Ω}
    (hy : valuation_point_condition 𝒲 D y) (k : ℕ) :
    valuation_point_condition 𝒲 D (y ^ k) ∧ derivation_square_zero_lift ρ χ 𝒲 D (y ^ k) = derivation_square_zero_lift ρ χ 𝒲 D y ^ k := by
  induction k with
  | zero =>
    refine ⟨by rw [pow_zero]; exact valuation_point_one 𝒲 D, ?_⟩
    rw [pow_zero, pow_zero, square_zero_lift_one ρ χ 𝒲 D hρ]
  | succ k ih =>
    rw [pow_succ, pow_succ, square_zero_lift_mul ρ χ 𝒲 D hρ ih.1 hy, ih.2]
    exact ⟨valuation_point_mul 𝒲 D ih.1 hy, rfl⟩

theorem square_zero_lift_prod_pow (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1) {n : ℕ}
    (q : Fin n → Ω) (hq : ∀ m, valuation_point_condition 𝒲 D (q m)) (e : Fin n → ℕ) :
    valuation_point_condition 𝒲 D (∏ m, q m ^ e m) ∧
      derivation_square_zero_lift ρ χ 𝒲 D (∏ m, q m ^ e m) = ∏ m, derivation_square_zero_lift ρ χ 𝒲 D (q m) ^ e m := by
  obtain ⟨h1, h2⟩ := square_zero_lift_prod ρ χ 𝒲 D hρ univ (fun m => q m ^ e m)
    fun m _ => (square_zero_lift_pow ρ χ 𝒲 D hρ (hq m) (e m)).1
  exact ⟨h1, h2.trans (prod_congr rfl fun m _ => (square_zero_lift_pow ρ χ 𝒲 D hρ (hq m) (e m)).2)⟩

theorem valuation_point_prod_condition [Nontrivial R] [IsAlgClosed Ω] (h_loc_23090 : log_derivative_cluster_sum_valuation_lt_one)
    (hρ : ∀ y : O, ρ y = 0 ↔ O.valuation (y : Ω) < 1)
    (hχ : ∀ y y' : Ω, y' ≠ 0 → (χ y = χ y' ↔ O.valuation (y / y' - 1) < 1)) {n : ℕ}
    (F : Fin n → Ω) (hF : ∀ l, valuation_point_condition 𝒲 D (F l))
    (hP : ∀ j, 𝒲.SquareCornerBounds D ((∏ l, (1 - Polynomial.X * Polynomial.C (F l))).coeff j)) :
    ∑ l, (derivation_square_zero_lift ρ χ 𝒲 D (F l)).snd = 0 := by
  classical
  simp only [projector_snd_eq_character_mul]
  rw [← sum_fiberwise_of_maps_to (t := univ.image fun l => χ (F l)) (g := fun l => χ (F l))
    (fun l _ => mem_image_of_mem _ (mem_univ l))]
  refine sum_eq_zero fun c hc => ?_
  obtain ⟨l₀, -, rfl⟩ := mem_image.1 hc
  by_cases h0 : F l₀ = 0
  · refine sum_eq_zero fun l hl => ?_
    rw [(mem_filter.1 hl).2, h0, map_zero, zero_mul]
  have hH := (hF l₀).resolve_left h0
  have hcan := h_loc_23090 Ω O N n 1 𝒲 D (fun l _ => F l) (fun _ => F l₀) l₀ 0 (fun l _ => hF l)
    (fun _ => ⟨hH.1, by rw [div_self h0]; exact O.one_mem⟩) (by rw [div_self h0, map_one])
    (fun α => by
      have := hP (α 0)
      rw [← coeff_prod_linear_eq_univariate] at this
      exact this)
  obtain ⟨T, hT, hcan⟩ : ∃ T : Finset (Fin n),
      (∀ l, l ∈ T ↔ ∀ _ : Fin 1, O.valuation ((F l - F l₀) / F l₀) < 1) ∧
        O.valuation (∑ l ∈ T, (D (F l) / F l - 𝒲.ch (F l))) < 1 :=
    ⟨_, fun l => by simp, hcan⟩
  have h_loc_24518 : T = univ.filter fun l => χ (F l) = χ (F l₀) := by
    ext l
    rw [hT, mem_filter, hχ _ _ h0, sub_div, div_self h0]
    simp
  have h_ne_zero_192 : ∀ l ∈ T, F l ≠ 0 := by
    intro l hl hlo_200
    rw [h_loc_24518, mem_filter, hlo_200, map_zero] at hl
    exact (map_ne_zero χ).2 h0 hl.2.symm
  have h_mem_1615 : ∀ l ∈ T, local_derivation_defect 𝒲 D (F l) ∈ O := fun l hl =>
    local_derivation_defect_mem 𝒲 D ((hF l).resolve_left (h_ne_zero_192 l hl)).1 ((hF l).resolve_left (h_ne_zero_192 l hl)).2
  have hrw : ∀ l ∈ univ.filter (fun l => χ (F l) = χ (F l₀)),
      χ (F l) * prime_local_projector ρ (local_derivation_defect 𝒲 D (F l)) = χ (F l₀) * prime_local_projector ρ (local_derivation_defect 𝒲 D (F l)) :=
    fun l hl => by rw [(mem_filter.1 hl).2]
  rw [sum_congr rfl hrw, ← mul_sum, ← h_loc_24518, ← prime_local_projector_sum ρ T _ h_mem_1615,
    (local_projector_eq_zero_iff ρ hρ (sum_mem h_mem_1615)).2 hcan, mul_zero]

end Dual

def adjusted_multiplicity {n c : ℕ} (M : Finset (Fin n)) (T : Fin c → Finset (Fin n)) (a : Fin c → ℕ)
    (o : Option (Fin n)) (m : Fin n) : ℕ :=
  (if m ∈ M then 1 else 0) + (if o = some m then 1 else 0) + ∑ j, if m ∈ T j then a j else 0

theorem prod_pow_adjusted_multiplicity {A : Type} [CommMonoid A] {n c : ℕ} (M : Finset (Fin n))
    (T : Fin c → Finset (Fin n)) (a : Fin c → ℕ) (o : Option (Fin n)) (z : Fin n → A) :
    ∏ m, z m ^ adjusted_multiplicity M T a o m =
      (∏ m ∈ M, z m) * o.elim 1 z * ∏ j, (∏ m ∈ T j, z m) ^ a j := by
  classical
  simp only [adjusted_multiplicity, pow_add, prod_mul_distrib]
  congr 1
  · congr 1
    · simp [pow_ite, prod_ite_mem]
    · cases o <;> simp [pow_ite, prod_ite_eq]
  · simp_rw [← prod_pow_eq_pow_sum]
    rw [prod_comm]
    refine prod_congr rfl fun j _ => ?_
    simp [pow_ite, prod_ite_mem, prod_pow]

theorem sum_eval_of_monomial_relations {R : Type} [CommRing R] {n c : ℕ}
    (z : Fin n → Fin n → DualNumber R) (M : Finset (Fin n)) (T : Fin c → Finset (Fin n))
    (o : Option (Fin n)) (P : MvPolynomial (Fin c) R)
    (h : ∀ a ∈ P.support, ∑ l, (∏ m, z l m ^ adjusted_multiplicity M T (⇑a) o m).snd = 0) :
    ∑ l, ((∏ m ∈ M, z l m) * o.elim 1 (z l) *
      MvPolynomial.aeval (fun j => ∏ m ∈ T j, z l m) P).snd = 0 := by
  have hl : ∀ l, ((∏ m ∈ M, z l m) * o.elim 1 (z l) *
      MvPolynomial.aeval (fun j => ∏ m ∈ T j, z l m) P).snd =
        ∑ a ∈ P.support, P.coeff a * (∏ m, z l m ^ adjusted_multiplicity M T (⇑a) o m).snd := by
    intro l
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', mul_sum, TrivSqZeroExt.snd_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [prod_pow_adjusted_multiplicity, mul_left_comm, TrivSqZeroExt.algebraMap_eq_inl, DualNumber.snd_mul,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, zero_mul, add_zero]
  rw [sum_congr rfl fun l _ => hl l, sum_comm]
  exact sum_eq_zero fun a ha => by rw [← mul_sum, h a ha, mul_zero]

end w_arith.V.number_field_polynomial_2.ProductCoefficients
