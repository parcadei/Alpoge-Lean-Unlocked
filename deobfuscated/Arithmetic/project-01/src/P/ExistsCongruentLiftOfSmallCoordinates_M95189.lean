import P.ContDiffAtComplexLinearApply_M39456
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace AlgebraicCoordinates_1.admissible_local_sections
open MvPolynomial E291425
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
noncomputable section

abbrev root_coroot_span : Filter ℕ := hyperfilter ℕ
def exists_finite_level_representatives {X : Type} (a : Germ root_coroot_span X) : ℕ → X := Quotient.out a
section
variable {X : Type}
theorem representative_germ_eq (a : Germ root_coroot_span X) : ((exists_finite_level_representatives a : ℕ → X) : Germ root_coroot_span X) = a := Quotient.out_eq' a
theorem germ_representative_eventually_eq (f : ℕ → X) : ∀ᶠ n in root_coroot_span, exists_finite_level_representatives (f : Germ root_coroot_span X) n = f n := Germ.coe_eq.1 (representative_germ_eq _)
theorem finite_level_representatives_congr {a b : Germ root_coroot_span X} : a = b ↔ ∀ᶠ n in root_coroot_span, exists_finite_level_representatives a n = exists_finite_level_representatives b n :=
  ⟨fun h => h ▸ .of_forall fun _ => rfl, fun h => (representative_germ_eq a).symm.trans ((Germ.coe_eq.2 h).trans (representative_germ_eq b))⟩
theorem uniform_threshold_of_eventually (c : ℕ) : ∀ᶠ n in root_coroot_span, c ≤ n := (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le) (eventually_ge_atTop c)
theorem eventually_not_of_not_eventually {p : ℕ → Prop} (h : ¬ ∀ᶠ n in root_coroot_span, p n) : ∀ᶠ n in root_coroot_span, ¬ p n := Ultrafilter.eventually_not.2 h
theorem eventually_eq_of_finite {m : ℕ → ℕ} {b : ℕ} (h : ∀ᶠ n in root_coroot_span, m n ≤ b) : ∃ e ≤ b, ∀ᶠ n in root_coroot_span, m n = e := by
  obtain ⟨e, h1, h2⟩ := (Ultrafilter.eventually_exists_mem_iff (f := hyperfilter ℕ) (P := fun e n => m n = e)
    (Set.finite_Iic b)).1 (h.mono fun n h => ⟨_, h, rfl⟩)
  exact ⟨e, h1, h2⟩
theorem map_eval_two_eq_projection {p : ℕ → X → Prop} (h : ∀ x : ℕ → X, ∀ᶠ n in root_coroot_span, p n (x n)) : ∀ᶠ n in root_coroot_span, ∀ x, p n x := by
  by_contra e
  obtain ⟨x, hx⟩ := ((eventually_not_of_not_eventually e).mono fun _ => not_forall.1).choice
  obtain ⟨n, a, b⟩ := (hx.and (h x)).exists
  exact a b
def exi_110 {τ : Type} (n : ℕ) (y : τ → Germ root_coroot_span X) : τ → X := fun i => exists_finite_level_representatives (y i) n
theorem exists_germ_representatives {τ : Type} [Finite τ] (x : ℕ → τ → X) : ∃ y : τ → Germ root_coroot_span X, ∀ᶠ n in root_coroot_span, exi_110 n y = x n :=
  ⟨fun i => (fun n => x n i : ℕ → X), (eventually_all.2 fun i => germ_representative_eventually_eq fun n => x n i).mono fun _ => _root_.funext⟩
theorem eventually_forall_of_all_sequences {τ : Type} [Finite τ] {p : ℕ → (τ → X) → Prop} (h : ∀ y : τ → Germ root_coroot_span X, ∀ᶠ n in root_coroot_span, p n (exi_110 n y)) :
    ∀ᶠ n in root_coroot_span, ∀ x, p n x := map_eval_two_eq_projection fun x => (exists_germ_representatives x).elim fun y e => (e.and (h y)).mono fun _ a => a.1 ▸ a.2
end

variable {K τ τ' : Type} [Field K]
abbrev exists_congruent_lift_of_small_coordinates (K : Type) [Field K] : (ℕ → K) →+* Germ root_coroot_span K := Germ.coeRingHom root_coroot_span
abbrev germ_algebra (K : Type) [Field K] : Algebra K (Germ root_coroot_span K) := ((exists_congruent_lift_of_small_coordinates K).comp (Pi.constRingHom ℕ K)).toAlgebra
instance [CharZero K] : CharZero (Germ root_coroot_span K) := ((exists_congruent_lift_of_small_coordinates K).comp (Pi.constRingHom ℕ K)).charZero_iff
  (RingHom.injective _) |>.1 inferInstance
instance [IsAlgClosed K] : IsAlgClosed (Germ root_coroot_span K) := .of_exists_root _ fun p hm hi => by
  obtain ⟨P, rfl, h1, h2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective (f := exists_congruent_lift_of_small_coordinates K) Quot.mk_surjective p) hm
  choose x hx using fun i => IsAlgClosed.exists_root (P.map (Pi.evalRingHom (fun _ => K) i))
    (Polynomial.natDegree_pos_iff_degree_pos.1 (by rw [h2.natDegree_map, h1]; exact hi.natDegree_pos)).ne'
  refine ⟨exists_congruent_lift_of_small_coordinates K x, ?_⟩
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, show P.eval x = 0 from _root_.funext fun i =>
    (Polynomial.eval₂_at_apply (Pi.evalRingHom (fun _ => K) i) x).symm.trans ((Polynomial.eval_map _ _).symm.trans (hx i)),
    map_zero]
theorem eventually_representative_eq {a : Germ root_coroot_span K} {f : ℕ → K} (h : a = f) : ∀ᶠ n in root_coroot_span, exists_finite_level_representatives a n = f n := h ▸ germ_representative_eventually_eq f
theorem representation_of_zero_constraints : ∀ᶠ n in root_coroot_span, exists_finite_level_representatives (0 : Germ root_coroot_span K) n = 0 := germ_representative_eventually_eq fun _ => 0
theorem germ_one_eventually_eq_one : ∀ᶠ n in root_coroot_span, exists_finite_level_representatives (1 : Germ root_coroot_span K) n = 1 := germ_representative_eventually_eq fun _ => 1
theorem representative_add (a b : Germ root_coroot_span K) : ∀ᶠ n in root_coroot_span, exists_finite_level_representatives (a + b) n = exists_finite_level_representatives a n + exists_finite_level_representatives b n :=
  eventually_representative_eq (f := exists_finite_level_representatives a + exists_finite_level_representatives b) (by rw [Germ.coe_add, representative_germ_eq, representative_germ_eq])
theorem level_representative_mul (a b : Germ root_coroot_span K) : ∀ᶠ n in root_coroot_span, exists_finite_level_representatives (a * b) n = exists_finite_level_representatives a n * exists_finite_level_representatives b n :=
  eventually_representative_eq (f := exists_finite_level_representatives a * exists_finite_level_representatives b) (by rw [Germ.coe_mul, representative_germ_eq, representative_germ_eq])
theorem finite_representative_neg (a : Germ root_coroot_span K) : ∀ᶠ n in root_coroot_span, exists_finite_level_representatives (-a) n = -exists_finite_level_representatives a n := eventually_representative_eq (f := -exists_finite_level_representatives a) (by rw [Germ.coe_neg, representative_germ_eq])
theorem finite_representative_inv (a : Germ root_coroot_span K) : ∀ᶠ n in root_coroot_span, exists_finite_level_representatives a⁻¹ n = (exists_finite_level_representatives a n)⁻¹ := eventually_representative_eq (f := (exists_finite_level_representatives a)⁻¹) (by rw [Germ.coe_inv, representative_germ_eq])
theorem representative_div (a b : Germ root_coroot_span K) : ∀ᶠ n in root_coroot_span, exists_finite_level_representatives (a / b) n = exists_finite_level_representatives a n / exists_finite_level_representatives b n :=
  eventually_representative_eq (f := exists_finite_level_representatives a / exists_finite_level_representatives b) (by rw [Germ.coe_div, representative_germ_eq, representative_germ_eq])
theorem eq_zero_iff_eventually_representative_zero {a : Germ root_coroot_span K} : a = 0 ↔ ∀ᶠ n in root_coroot_span, exists_finite_level_representatives a n = 0 :=
  ⟨fun h => h ▸ representation_of_zero_constraints, fun h => (representative_germ_eq a).symm.trans (Germ.coe_eq.2 h)⟩
theorem eventually_representative_ne_zero_1 {a : Germ root_coroot_span K} (h : a ≠ 0) : ∀ᶠ n in root_coroot_span, exists_finite_level_representatives a n ≠ 0 := eventually_not_of_not_eventually (mt eq_zero_iff_eventually_representative_zero.2 h)
theorem reduction_ne_zero_of_even {y : τ → Germ root_coroot_span K} (h : y ≠ 0) : ∀ᶠ n in root_coroot_span, exi_110 n y ≠ 0 :=
  (Function.ne_iff.1 h).elim fun i hi => (eventually_representative_ne_zero_1 hi).mono fun _ a => Function.ne_iff.2 ⟨i, a⟩
def germ_subfield (E : ℕ → Subfield K) : Subfield (Germ root_coroot_span K) where
  carrier := {a | ∀ᶠ n in root_coroot_span, exists_finite_level_representatives a n ∈ E n}
  mul_mem' {a b} h h' := by filter_upwards [h, h', level_representative_mul a b] with n x y z using z ▸ mul_mem x y
  one_mem' := germ_one_eventually_eq_one.mono fun _ h => by rw [h]; exact one_mem _
  add_mem' {a b} h h' := by filter_upwards [h, h', representative_add a b] with n x y z using z ▸ add_mem x y
  zero_mem' := representation_of_zero_constraints.mono fun _ h => by rw [h]; exact zero_mem _
  neg_mem' {a} h := by filter_upwards [h, finite_representative_neg a] with n x z using z ▸ neg_mem x
  inv_mem' a h := by filter_upwards [h, finite_representative_inv a] with n x z using z ▸ inv_mem x

def power_series_map_of_derivations (n : ℕ) (A : MvPolynomial τ (Germ root_coroot_span K)) : MvPolynomial τ K := ∑ α ∈ A.support, monomial α (exists_finite_level_representatives (A.coeff α) n)
variable {A B : MvPolynomial τ (Germ root_coroot_span K)}
open Classical in
theorem coeff_finite_level_lift (n : ℕ) (α : τ →₀ ℕ) : (power_series_map_of_derivations n A).coeff α = if α ∈ A.support then exists_finite_level_representatives (A.coeff α) n else 0 := by
  simp only [power_series_map_of_derivations, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
theorem eventually_coeff_eq_representative_1 : ∀ᶠ n in root_coroot_span, ∀ (A : MvPolynomial τ (Germ root_coroot_span K)) α, (power_series_map_of_derivations n A).coeff α = exists_finite_level_representatives (A.coeff α) n :=
  (representation_of_zero_constraints (K := K)).mono fun n h A α => by
    rw [coeff_finite_level_lift]
    split_ifs with e
    exacts [rfl, by rw [notMem_support_iff.1 e, h]]
theorem scalar_ne_zero_of_valued_family {n : ℕ} {α : τ →₀ ℕ} (h : (power_series_map_of_derivations n A).coeff α ≠ 0) : A.coeff α ≠ 0 := fun e =>
  h (by rw [coeff_finite_level_lift, if_neg (notMem_support_iff.2 e)])
theorem weighted_homogeneous_series_map {M : Type} [AddCommMonoid M] {w : τ → M} {e : M} (h : A.IsWeightedHomogeneous w e) (n : ℕ) :
    (power_series_map_of_derivations n A).IsWeightedHomogeneous w e := fun _ a => h (scalar_ne_zero_of_valued_family a)
theorem homogeneous_power_series_map {e : ℕ} (h : A.IsHomogeneous e) (n : ℕ) : (power_series_map_of_derivations n A).IsHomogeneous e := weighted_homogeneous_series_map h n
theorem exists_derivation_preserving_support (A : MvPolynomial τ (Germ root_coroot_span K)) : ∀ᶠ n in root_coroot_span, (power_series_map_of_derivations n A).support = A.support := by
  filter_upwards [eventually_coeff_eq_representative_1 (τ := τ) (K := K), (eventually_all_finset A.support).2 fun α h => eventually_representative_ne_zero_1 (mem_support_iff.1 h)]
    with n a b
  exact Finset.ext fun α => ⟨fun h => mem_support_iff.2 (scalar_ne_zero_of_valued_family (mem_support_iff.1 h)),
    fun h => mem_support_iff.2 ((a A α).trans_ne (b α h))⟩
theorem eventually_total_degree_eq (A : MvPolynomial τ (Germ root_coroot_span K)) : ∀ᶠ n in root_coroot_span, (power_series_map_of_derivations n A).totalDegree = A.totalDegree :=
  (exists_derivation_preserving_support A).mono fun _ h => by rw [totalDegree, h, totalDegree]
theorem homogeneous_of_power_series_map {e : ℕ} (h : ∀ᶠ n in root_coroot_span, (power_series_map_of_derivations n A).IsHomogeneous e) : A.IsHomogeneous e :=
  (h.and (exists_derivation_preserving_support A)).exists.elim fun _ a _ b => a.1 (mem_support_iff.1 (a.2.ge (mem_support_iff.2 b)))
theorem eq_iff_eventually_map_eq : A = B ↔ ∀ᶠ n in root_coroot_span, power_series_map_of_derivations n A = power_series_map_of_derivations n B := ⟨fun h => h ▸ .of_forall fun _ => rfl, fun h =>
  MvPolynomial.ext _ _ fun α => finite_level_representatives_congr.2 ((h.and eventually_coeff_eq_representative_1).mono fun _ a => by rw [← a.2, ← a.2, a.1])⟩
theorem derivation_series_zero (n : ℕ) : power_series_map_of_derivations n (0 : MvPolynomial τ (Germ root_coroot_span K)) = 0 := by simp [power_series_map_of_derivations]
theorem eventually_power_series_map_ne_zero (h : A ≠ 0) : ∀ᶠ n in root_coroot_span, power_series_map_of_derivations n A ≠ 0 := eventually_not_of_not_eventually fun e => h (eq_iff_eventually_map_eq.2 (e.mono fun n a => a.trans (derivation_series_zero n).symm))
theorem eventually_singular_etale_chart (h : CommonFormallyEtaleHypersurfaceChart A) : ∀ᶠ n in root_coroot_span, CommonFormallyEtaleHypersurfaceChart (power_series_map_of_derivations n A) :=
  (eventually_power_series_map_ne_zero h.1).mono fun n a => (CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous (homogeneous_power_series_map h.2 n) a).1
theorem coordinate_evaluation_equals_coefficient_map (P : MvPolynomial τ (ℕ → K)) : ∀ᶠ n in root_coroot_span, power_series_map_of_derivations n (map (exists_congruent_lift_of_small_coordinates K) P) = map (Pi.evalRingHom (fun _ => K) n) P := by
  filter_upwards [eventually_coeff_eq_representative_1 (τ := τ) (K := K), (eventually_all_finset P.support).2 fun α _ => germ_representative_eventually_eq (P.coeff α),
    representation_of_zero_constraints (K := K)] with n a b c
  ext α
  rw [a, coeff_map, coeff_map]
  by_cases e : α ∈ P.support
  exacts [b α e, by rw [notMem_support_iff.1 e, map_zero, c, map_zero]]
theorem exists_polynomial_lift_of_germs (A : MvPolynomial τ (Germ root_coroot_span K)) : ∃ P, map (exists_congruent_lift_of_small_coordinates K) P = A := map_surjective _ Quot.mk_surjective A
theorem eventually_series_map_const (P : MvPolynomial τ K) : ∀ᶠ n in root_coroot_span, power_series_map_of_derivations n (map ((exists_congruent_lift_of_small_coordinates K).comp (Pi.constRingHom ℕ K)) P) = P :=
  (coordinate_evaluation_equals_coefficient_map (map (Pi.constRingHom ℕ K) P)).mono fun _ h => by rw [← map_map, h, map_map]; exact map_id P
theorem power_series_map_substitution [Finite τ] (F : τ → MvPolynomial τ' (Germ root_coroot_span K)) (A : MvPolynomial τ (Germ root_coroot_span K)) :
    ∀ᶠ n in root_coroot_span, power_series_map_of_derivations n (bind₁ F A) = bind₁ (fun i => power_series_map_of_derivations n (F i)) (power_series_map_of_derivations n A) := by
  obtain ⟨A, rfl⟩ := exists_polynomial_lift_of_germs A
  choose G e using fun i => exists_polynomial_lift_of_germs (F i)
  obtain rfl := _root_.funext e
  filter_upwards [coordinate_evaluation_equals_coefficient_map A, coordinate_evaluation_equals_coefficient_map (bind₁ G A), eventually_all.2 fun i => coordinate_evaluation_equals_coefficient_map (G i)] with n a b c
  rw [← map_bind₁, a, b, map_bind₁, _root_.funext c]
theorem derivation_power_series_map_add (A B : MvPolynomial τ (Germ root_coroot_span K)) : ∀ᶠ n in root_coroot_span, power_series_map_of_derivations n (A + B) = power_series_map_of_derivations n A + power_series_map_of_derivations n B := by
  obtain ⟨A, rfl⟩ := exists_polynomial_lift_of_germs A
  obtain ⟨B, rfl⟩ := exists_polynomial_lift_of_germs B
  filter_upwards [coordinate_evaluation_equals_coefficient_map A, coordinate_evaluation_equals_coefficient_map B, coordinate_evaluation_equals_coefficient_map (A + B)] with n a b c
  rw [← map_add, a, b, c, map_add]
theorem derivation_series_mul (A B : MvPolynomial τ (Germ root_coroot_span K)) : ∀ᶠ n in root_coroot_span, power_series_map_of_derivations n (A * B) = power_series_map_of_derivations n A * power_series_map_of_derivations n B := by
  obtain ⟨A, rfl⟩ := exists_polynomial_lift_of_germs A
  obtain ⟨B, rfl⟩ := exists_polynomial_lift_of_germs B
  filter_upwards [coordinate_evaluation_equals_coefficient_map A, coordinate_evaluation_equals_coefficient_map B, coordinate_evaluation_equals_coefficient_map (A * B)] with n a b c
  rw [← map_mul, a, b, c, map_mul]
theorem polynomial_lift_constant (c : Germ root_coroot_span K) : ∀ᶠ n in root_coroot_span, power_series_map_of_derivations n (C c : MvPolynomial τ _) = C (exists_finite_level_representatives c n) :=
  (coordinate_evaluation_equals_coefficient_map (C (exists_finite_level_representatives c) : MvPolynomial τ _)).mono fun _ h => by
    rw [map_C, map_C, show exists_congruent_lift_of_small_coordinates K (exists_finite_level_representatives c) = c from representative_germ_eq c] at h; exact h
theorem derivation_series_variable (i : τ) : ∀ᶠ n in root_coroot_span, power_series_map_of_derivations n (X i : MvPolynomial τ (Germ root_coroot_span K)) = X i :=
  (coordinate_evaluation_equals_coefficient_map (X i : MvPolynomial τ (ℕ → K))).mono fun _ h => by rwa [map_X, map_X] at h
theorem power_series_map_pderiv (i : τ) (A : MvPolynomial τ (Germ root_coroot_span K)) : ∀ᶠ n in root_coroot_span, power_series_map_of_derivations n (pderiv i A) = pderiv i (power_series_map_of_derivations n A) := by
  obtain ⟨A, rfl⟩ := exists_polynomial_lift_of_germs A
  filter_upwards [coordinate_evaluation_equals_coefficient_map A, coordinate_evaluation_equals_coefficient_map (pderiv i A)] with n a b
  rw [pderiv_map, a, b, pderiv_map]
theorem specialization_eq_eval (y : τ → Germ root_coroot_span K) (A : MvPolynomial τ (Germ root_coroot_span K)) :
    ∀ᶠ n in root_coroot_span, exists_finite_level_representatives (eval y A) n = eval (exi_110 n y) (power_series_map_of_derivations n A) := by
  obtain ⟨A, rfl⟩ := exists_polynomial_lift_of_germs A
  filter_upwards [coordinate_evaluation_equals_coefficient_map A, eventually_representative_eq (a := eval y (map (exists_congruent_lift_of_small_coordinates K) A)) (f := eval (fun i => exists_finite_level_representatives (y i)) A) (by
    refine Eq.trans ?_ (eval₂_comp (exists_congruent_lift_of_small_coordinates K) (fun i => exists_finite_level_representatives (y i)) A).symm
    rw [eval_map]
    exact congrArg (eval₂ _ · A) (_root_.funext fun i => (representative_germ_eq (y i)).symm))] with n a b
  rw [a, b, eval_map]
  exact eval₂_comp (Pi.evalRingHom (fun _ => K) n) _ A
theorem hom_103 {y : τ → Germ root_coroot_span K} : eval y A = 0 ↔ ∀ᶠ n in root_coroot_span, eval (exi_110 n y) (power_series_map_of_derivations n A) = 0 :=
  eq_zero_iff_eventually_representative_zero.trans (eventually_congr ((specialization_eq_eval y A).mono fun _ h => by rw [h]))

variable [Finite τ]
theorem exists_lift_of_eventually_bounded_degree (P : ℕ → MvPolynomial τ K) {b : ℕ} (h : ∀ᶠ n in root_coroot_span, (P n).totalDegree ≤ b) :
    ∃ A, ∀ᶠ n in root_coroot_span, power_series_map_of_derivations n A = P n := by
  classical
  refine ⟨_, ((coordinate_evaluation_equals_coefficient_map (∑ α ∈ (Finsupp.finite_of_degree_le (σ := τ) b).toFinset,
    monomial α fun n => (P n).coeff α)).and h).mono fun n a => a.1.trans (MvPolynomial.ext _ _ fun α => ?_)⟩
  simp only [coeff_map, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with e
  · rfl
  · exact (map_zero _).trans (notMem_support_iff.1 fun q => e ((Set.Finite.mem_toFinset _).2
      ((le_totalDegree q).trans a.2))).symm
theorem power_series_map_dvd : A ∣ B ↔ ∀ᶠ n in root_coroot_span, power_series_map_of_derivations n A ∣ power_series_map_of_derivations n B := by
  refine ⟨fun ⟨c, h⟩ => (derivation_series_mul A c).mono fun n a => ⟨_, h ▸ a⟩, fun h => ?_⟩
  rcases eq_or_ne B 0 with rfl | b
  · exact dvd_zero A
  obtain ⟨c, hc⟩ := h.choice
  obtain ⟨c', e⟩ := exists_lift_of_eventually_bounded_degree c (b := B.totalDegree) (by
    filter_upwards [hc, eventually_power_series_map_ne_zero b, eventually_total_degree_eq B] with n x y z
    exact z ▸ totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ x.symm) y)
  exact ⟨c', eq_iff_eventually_map_eq.2 (by filter_upwards [hc, e, derivation_series_mul A c'] with n x y z using by rw [z, y, x])⟩
theorem is_unit_iff_eventually_is_unit : IsUnit A ↔ ∀ᶠ n in root_coroot_span, IsUnit (power_series_map_of_derivations n A) := by
  rw [isUnit_iff_dvd_one, power_series_map_dvd]
  exact eventually_congr ((eventually_series_map_const (1 : MvPolynomial τ K)).mono fun _ h => by
    rw [map_one] at h; rw [h, isUnit_iff_dvd_one])
theorem prime_iff_eventually_prime : Prime A ↔ ∀ᶠ n in root_coroot_span, Prime (power_series_map_of_derivations n A) := by
  simp only [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨fun h => ?_, fun h => ⟨fun u => ((is_unit_iff_eventually_is_unit.1 u).and h).exists.elim fun _ a => a.2.not_isUnit a.1,
    fun b c e => ?_⟩⟩
  · filter_upwards [eventually_not_of_not_eventually (mt is_unit_iff_eventually_is_unit.2 h.not_isUnit), map_eval_two_eq_projection (p := fun n (x : _ × _) => power_series_map_of_derivations n A = x.1 * x.2 →
      IsUnit x.1 ∨ IsUnit x.2) fun x => by
        by_cases e : ∀ᶠ n in root_coroot_span, power_series_map_of_derivations n A = (x n).1 * (x n).2
        · obtain ⟨b, hb⟩ := exists_lift_of_eventually_bounded_degree (fun n => (x n).1) (b := A.totalDegree) (by
            filter_upwards [e, eventually_power_series_map_ne_zero h.ne_zero, eventually_total_degree_eq A] with n x y z
            exact z ▸ totalDegree_le_of_dvd_of_isDomain (Dvd.intro _ x.symm) y)
          obtain ⟨c, hc⟩ := exists_lift_of_eventually_bounded_degree (fun n => (x n).2) (b := A.totalDegree) (by
            filter_upwards [e, eventually_power_series_map_ne_zero h.ne_zero, eventually_total_degree_eq A] with n x y z
            exact z ▸ totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ x.symm) y)
          rcases h.isUnit_or_isUnit (eq_iff_eventually_map_eq.2 (by
            filter_upwards [e, hb, hc, derivation_series_mul b c] with n x y z w using by rw [w, y, z, x])) with u | u
          exacts [((is_unit_iff_eventually_is_unit.1 u).and hb).mono fun _ a _ => .inl (a.2 ▸ a.1),
            ((is_unit_iff_eventually_is_unit.1 u).and hc).mono fun _ a _ => .inr (a.2 ▸ a.1)]
        · exact (eventually_not_of_not_eventually e).mono fun _ a b => (a b).elim] with n a b
    exact ⟨a, fun x y => b (x, y)⟩
  · exact (Ultrafilter.eventually_or.1 ((h.and (derivation_series_mul b c)).mono fun _ a => a.1.isUnit_or_isUnit (e ▸ a.2))).imp
      is_unit_iff_eventually_is_unit.2 is_unit_iff_eventually_is_unit.2

theorem transfer [IsAlgClosed K] {Z : Set (MvPolynomial τ K)} {H : MvPolynomial τ K}
    (h : ∀ y, (∀ G ∈ Z, eval y G = 0) → eval y H = 0) {L : Type} [Field L] [Algebra K L] (y : τ → L)
    (hy : ∀ G ∈ Z, aeval y G = 0) : aeval y H = 0 := by
  obtain ⟨n, hn⟩ : H ∈ (Ideal.span Z).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), mem_vanishingIdeal_iff]
    exact fun x hx => h x fun G e => hx G (Ideal.subset_span e)
  exact eq_zero_of_pow_eq_zero ((map_pow _ _ _).symm.trans
    ((Ideal.span_le (I := RingHom.ker (aeval y : MvPolynomial τ K →ₐ[K] L))).2 hy hn))

end
end AlgebraicCoordinates_1.admissible_local_sections
