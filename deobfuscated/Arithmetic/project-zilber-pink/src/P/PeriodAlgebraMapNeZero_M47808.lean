module
public import P.PeriodCoefficientAlgebra_M81914
public import P.HasDerivAtAffineLine_M88450

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses

def matrix_family_condition (m : ℕ) (F : matrix_index_family_3 g) : Prop :=
  ∀ x x' : period_domain_open g, (∀ t, t ≠ .inr none → x.1 t = x'.1 t) →
    x'.1 (.inr none) ^ m * F.1 x = x.1 (.inr none) ^ m * F.1 x'

theorem matrix_family_condition.add {m : ℕ} {F G : matrix_index_family_3 g} (hF : matrix_family_condition m F)
    (hG : matrix_family_condition m G) : matrix_family_condition m (F + G) := fun x x' h => by
  show _ * (F.1 x + G.1 x) = _ * (F.1 x' + G.1 x')
  rw [mul_add, mul_add, hF x x' h, hG x x' h]

theorem matrix_family_condition.mul {m n : ℕ} {F G : matrix_index_family_3 g} (hF : matrix_family_condition m F)
    (hG : matrix_family_condition n G) : matrix_family_condition (m + n) (F * G) := fun x x' h => by
  show _ * (F.1 x * G.1 x) = _ * (F.1 x' * G.1 x')
  linear_combination (x'.1 (.inr none) ^ n * G.1 x) * hF x x' h + (x.1 (.inr none) ^ m * F.1 x') * hG x x' h

theorem zero_has_weight (m : ℕ) : matrix_family_condition m (0 : matrix_index_family_3 g) := fun x x' _ => by
  show _ * 0 = _ * 0
  simp

theorem polynomial_algebra_map_degree_zero (F : polynomial_index_space_1 g) : matrix_family_condition 0 (polynomial_algebra_map g F) := by
  intro x x' h
  have e : (⟨fun s => x.1 (.inl s), x.2⟩ : complex_coordinate_domain g) = ⟨fun s => x'.1 (.inl s), x'.2⟩ :=
    Subtype.ext (funext fun s => h (.inl s) (by simp))
  show _ * F.1 ⟨fun s => x.1 (.inl s), x.2⟩ = _ * F.1 ⟨fun s => x'.1 (.inl s), x'.2⟩
  rw [e, pow_zero, pow_zero]

theorem theta_period_weight_one (M : ℕ) (c : Der_100 g M) :
    matrix_family_condition 1 (theta_period_value (g := g) M c) := by
  intro x x' h
  have e1 : (fun t => x.1 (.inl t)) = fun t => x'.1 (.inl t) := funext fun t => h _ (by simp)
  have e2 : (fun j => x.1 (.inr (some j))) = fun j => x'.1 (.inr (some j)) := funext fun j => h _ (by simp)
  show x'.1 (.inr none) ^ 1 * (x.1 (.inr none) * theta_partial_derivative 0 M (matrix_of_coordinates fun t => x.1 (.inl t))
      ((1 : ℂ) • fun j => x.1 (.inr (some j))) c) = x.1 (.inr none) ^ 1 * (x'.1 (.inr none) *
      theta_partial_derivative 0 M (matrix_of_coordinates fun t => x'.1 (.inl t)) ((1 : ℂ) • fun j => x'.1 (.inr (some j))) c)
  rw [e1, e2]
  ring

theorem weight_prod {ι : Type} (s : Finset ι) (f : ι → matrix_index_family_3 g)
    (hf : ∀ i, matrix_family_condition 1 (f i)) : matrix_family_condition s.card (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polynomial_algebra_map_degree_zero (g := g) 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
    exact (hf a).mul ih

abbrev period_subfield (g : ℕ) : Subfield (period_scalar_algebra g) := (period_fraction_map g).fieldRange

theorem period_map_algebra_map_1 (F : polynomial_index_space_1 g) :
    period_fraction_map g (algebraMap (polynomial_index_space_1 g) (FractionRing (polynomial_index_space_1 g)) F) = period_algebra_map g F :=
  IsFractionRing.lift_algebraMap (g := (period_algebra_map g).toRingHom) period_algebra_map_injective F

theorem polynomial_map_eq_period_map (F : polynomial_index_space_1 g) :
    algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) (polynomial_algebra_map g F) = period_algebra_map g F := rfl

theorem period_algebra_map_mem (F : polynomial_index_space_1 g) : period_algebra_map g F ∈ period_subfield g :=
  ⟨_, period_map_algebra_map_1 F⟩

theorem period_algebra_map_ne_zero {F : polynomial_index_space_1 g} (hF : F ≠ 0) : period_algebra_map g F ≠ 0 := fun h =>
  hF (period_algebra_map_injective (h.trans (map_zero (period_algebra_map g)).symm))

theorem exists_period_denominator {r : period_scalar_algebra g} (hr : r ∈ period_subfield g) :
    ∃ a b : polynomial_index_space_1 g, b ≠ 0 ∧ r * period_algebra_map g b = period_algebra_map g a := by
  obtain ⟨z, rfl⟩ := hr
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := polynomial_index_space_1 g) z
  refine ⟨a, b, nonZeroDivisors.ne_zero hb, ?_⟩
  rw [map_div₀, period_map_algebra_map_1, period_map_algebra_map_1,
    div_mul_cancel₀ (period_algebra_map g a) (period_algebra_map_ne_zero (nonZeroDivisors.ne_zero hb))]

def is_period_scalar (x : period_scalar_algebra g) : Prop :=
  ∃ F t : matrix_index_family_3 g, matrix_coordinate_alg_hom g t ≠ 0 ∧
    x * algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) t = algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) F

def period_scalar_subring (g : ℕ) : Subring (period_scalar_algebra g) where
  carrier := {x | is_period_scalar x}
  mul_mem' := by
    rintro x x' ⟨F, t, ht, h⟩ ⟨F', t', ht', h'⟩
    refine ⟨F * F', t * t', by rw [map_mul]; exact mul_ne_zero ht ht', ?_⟩
    rw [map_mul, map_mul, ← h, ← h']
    ring
  one_mem' := ⟨1, 1, by rw [map_one]; exact one_ne_zero, by simp⟩
  add_mem' := by
    rintro x x' ⟨F, t, ht, h⟩ ⟨F', t', ht', h'⟩
    refine ⟨F * t' + F' * t, t * t', by rw [map_mul]; exact mul_ne_zero ht ht', ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']
    ring
  zero_mem' := ⟨0, 1, by rw [map_one]; exact one_ne_zero, by simp⟩
  neg_mem' := by
    rintro x ⟨F, t, ht, h⟩
    exact ⟨-F, t, ht, by rw [map_neg, ← h]; ring⟩

open Classical in
def period_scalar_transform (x : period_scalar_algebra g) : period_scalar_algebra g :=
  if h : is_period_scalar x then
    period_algebra_map g (matrix_coordinate_alg_hom g h.choose) / period_algebra_map g (matrix_coordinate_alg_hom g h.choose_spec.choose)
  else 0

theorem period_scalar_cancellation {x : period_scalar_algebra g} {F t F' t' : matrix_index_family_3 g} (ht : matrix_coordinate_alg_hom g t ≠ 0)
    (ht' : matrix_coordinate_alg_hom g t' ≠ 0)
    (h : x * algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) t = algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) F)
    (h' : x * algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) t' = algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) F') :
    period_algebra_map g (matrix_coordinate_alg_hom g F) / period_algebra_map g (matrix_coordinate_alg_hom g t) =
      period_algebra_map g (matrix_coordinate_alg_hom g F') / period_algebra_map g (matrix_coordinate_alg_hom g t') := by
  rw [div_eq_div_iff (period_algebra_map_ne_zero (g := g) ht) (period_algebra_map_ne_zero (g := g) ht')]
  have key : F * t' = F' * t := by
    apply IsFractionRing.injective (matrix_index_family_3 g) (period_scalar_algebra g)
    rw [map_mul, map_mul, ← h, ← h']
    ring
  simpa only [map_mul] using congrArg (fun u => period_algebra_map g (matrix_coordinate_alg_hom g u)) key

theorem period_ratio_formula {x : period_scalar_algebra g} {F t : matrix_index_family_3 g} (ht : matrix_coordinate_alg_hom g t ≠ 0)
    (h : x * algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) t = algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) F) :
    period_scalar_transform x = period_algebra_map g (matrix_coordinate_alg_hom g F) / period_algebra_map g (matrix_coordinate_alg_hom g t) := by
  have hx : is_period_scalar x := ⟨F, t, ht, h⟩
  rw [period_scalar_transform, dite_eq_left hx]
  exact period_scalar_cancellation hx.choose_spec.choose_spec.1 ht hx.choose_spec.choose_spec.2 h

theorem algebra_map_mem_period_subring (F : matrix_index_family_3 g) : algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) F ∈ period_scalar_subring g :=
  ⟨F, 1, by rw [map_one]; exact one_ne_zero, by simp⟩

theorem period_map_eq_coordinate_map (F : matrix_index_family_3 g) :
    period_scalar_transform (algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) F) = period_algebra_map g (matrix_coordinate_alg_hom g F) := by
  rw [period_ratio_formula (F := F) (t := 1) (by rw [map_one]; exact one_ne_zero) (by rw [map_one, mul_one]), map_one,
    map_one, div_one]

theorem matrix_operator_add {x x' : period_scalar_algebra g} (hx : x ∈ period_scalar_subring g) (hx' : x' ∈ period_scalar_subring g) :
    period_scalar_transform (x + x') = period_scalar_transform x + period_scalar_transform x' := by
  obtain ⟨F, t, ht, h⟩ := hx
  obtain ⟨F', t', ht', h'⟩ := hx'
  rw [period_ratio_formula ht h, period_ratio_formula ht' h', period_ratio_formula (F := F * t' + F' * t)
    (by rw [map_mul]; exact mul_ne_zero ht ht') (by rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']; ring)]
  have h1 := period_algebra_map_ne_zero ht
  have h2 := period_algebra_map_ne_zero ht'
  simp only [map_add, map_mul]
  field_simp

theorem period_projection_mul_1 {x x' : period_scalar_algebra g} (hx : x ∈ period_scalar_subring g) (hx' : x' ∈ period_scalar_subring g) :
    period_scalar_transform (x * x') = period_scalar_transform x * period_scalar_transform x' := by
  obtain ⟨F, t, ht, h⟩ := hx
  obtain ⟨F', t', ht', h'⟩ := hx'
  rw [period_ratio_formula ht h, period_ratio_formula ht' h', period_ratio_formula (F := F * F') (by rw [map_mul]; exact mul_ne_zero ht ht')
    (by rw [map_mul, map_mul, ← h, ← h']; ring), map_mul, map_mul, map_mul, map_mul, mul_div_mul_comm]

theorem matrix_coordinate_sum {ι : Type} (s : Finset ι) (f : ι → period_scalar_algebra g) (hf : ∀ i ∈ s, f i ∈ period_scalar_subring g) :
    period_scalar_transform (∑ i ∈ s, f i) = ∑ i ∈ s, period_scalar_transform (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using period_map_eq_coordinate_map (g := g) 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, matrix_operator_add (hf a (Finset.mem_insert_self a s))
      (sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)), ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem generator_mem_and_fixed {r : period_scalar_algebra g} (hr : r ∈ period_subfield g) :
    r ∈ period_scalar_subring g ∧ period_scalar_transform r = r := by
  obtain ⟨a, b, hb, hab⟩ := exists_period_denominator hr
  have hb' : matrix_coordinate_alg_hom g (polynomial_algebra_map g b) ≠ 0 := by rwa [coordinate_map_left_inverse]
  refine ⟨⟨polynomial_algebra_map g a, polynomial_algebra_map g b, hb', hab⟩, ?_⟩
  rw [period_ratio_formula (F := polynomial_algebra_map g a) hb' hab, coordinate_map_left_inverse, coordinate_map_left_inverse, ← hab,
    mul_div_cancel_right₀ r (period_algebra_map_ne_zero hb)]

theorem derivation_mem_period_subring (j : Fin g) {x : period_scalar_algebra g} (hx : x ∈ period_scalar_subring g) :
    period_coord_derivation j x ∈ period_scalar_subring g := by
  obtain ⟨F, t, ht, h⟩ := hx
  refine ⟨t * matrix_family_coordinate_derivation j F - F * matrix_family_coordinate_derivation j t, t * t, by rw [map_mul]; exact mul_ne_zero ht ht, ?_⟩
  have hd := congrArg (period_coord_derivation j) h
  simp only [Derivation.leibniz, period_derivation_base_scalar, smul_eq_mul] at hd
  rw [map_sub, map_mul, map_mul, map_mul, ← h]
  linear_combination (algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) t) * hd

theorem det_mem_subfield_1 {K : Type} [Field K] (S : Subfield K) {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (hA : ∀ i j, A i j ∈ S) : A.det ∈ S := by
  rw [Matrix.det_apply]
  exact sum_mem fun σ _ => by rw [Units.smul_def]; exact zsmul_mem (prod_mem fun i _ => hA _ _) _

def iterated_period_operator (l : List (Fin g)) (x : period_scalar_algebra g) : period_scalar_algebra g :=
  l.foldr (fun j h => period_coord_derivation j h) x

theorem iterated_deriv_append_singleton (l : List (Fin g)) (j : Fin g) (x : period_scalar_algebra g) :
    iterated_period_operator (l ++ [j]) x = iterated_period_operator l (period_coord_derivation j x) := by
  simp [iterated_period_operator, List.foldr_append]

theorem iterated_period_operator_add (l : List (Fin g)) (x x' : period_scalar_algebra g) :
    iterated_period_operator l (x + x') = iterated_period_operator l x + iterated_period_operator l x' := by
  induction l with
  | nil => rfl
  | cons j l ih => exact (congrArg (period_coord_derivation j) ih).trans (map_add _ _ _)

theorem map_iterated_coordinate_derivation_1 (l : List (Fin g)) (F : matrix_index_family_3 g) :
    iterated_period_operator l (algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) F) =
      algebraMap (matrix_index_family_3 g) (period_scalar_algebra g) (l.foldr (fun j G => matrix_family_coordinate_derivation j G) F) := by
  induction l with
  | nil => rfl
  | cons j l ih => exact (congrArg (period_coord_derivation j) ih).trans (period_derivation_base_scalar _ _)

theorem iterated_deriv_mem_period_subring (l : List (Fin g)) {x : period_scalar_algebra g} (hx : x ∈ period_scalar_subring g) :
    iterated_period_operator l x ∈ period_scalar_subring g := by
  induction l with
  | nil => exact hx
  | cons j l ih => exact derivation_mem_period_subring j ih

theorem iterate_vanish_mul {a h : period_scalar_algebra g} (ha : a ∈ period_scalar_subring g) (hh : h ∈ period_scalar_subring g)
    (blo_104 : ∀ l, period_scalar_transform (iterated_period_operator l h) = 0) (l : List (Fin g)) : period_scalar_transform (iterated_period_operator l (a * h)) = 0 := by
  induction l using List.reverseRecOn generalizing a h with
  | nil => exact (period_projection_mul_1 ha hh).trans (by rw [show period_scalar_transform h = 0 from blo_104 [], mul_zero])
  | append_singleton l j ih =>
    have h_diff_78 := derivation_mem_period_subring j hh
    have hda := derivation_mem_period_subring j ha
    rw [iterated_deriv_append_singleton, Derivation.leibniz, smul_eq_mul, smul_eq_mul, iterated_period_operator_add,
      matrix_operator_add (iterated_deriv_mem_period_subring l (mul_mem ha h_diff_78)) (iterated_deriv_mem_period_subring l (mul_mem hh hda)),
      ih ha h_diff_78 (fun l' => by rw [← iterated_deriv_append_singleton]; exact blo_104 _), mul_comm h, ih hda hh blo_104, add_zero]

theorem descend_linear_relation {A L ι Λ : Type} [CommRing A] [IsDomain A] [Field L] [Algebra A L]
    (hA : Function.Injective (algebraMap A L)) [DecidableEq ι] (s : Finset ι) (w : ι → Λ → A) (c : ι → L)
    (hc : ∃ i ∈ s, c i ≠ 0) (h : ∀ p, ∑ i ∈ s, c i * algebraMap A L (w i p) = 0) :
    ∃ b : ι → A, (∃ i ∈ s, b i ≠ 0) ∧ ∀ p, ∑ i ∈ s, b i * w i p = 0 := by
  induction s using Finset.induction_on generalizing w c with
  | empty => simp at hc
  | insert j s hj ih =>
    have eva_108 : ∀ i ∈ s, i ≠ j := fun i hi => ne_of_mem_of_not_mem hi hj
    by_cases hw : ∀ p, w j p = 0
    · refine ⟨Pi.single j 1, ⟨j, Finset.mem_insert_self j s, by simp⟩, fun p => ?_⟩
      rw [Finset.sum_insert hj, hw p, mul_zero, zero_add]
      exact Finset.sum_eq_zero fun i hi => by rw [Pi.single_eq_of_ne (eva_108 i hi), zero_mul]
    push Not at hw
    obtain ⟨p₀, ha⟩ := hw
    by_cases hcs : ∃ i ∈ s, c i ≠ 0
    · obtain ⟨b', ⟨i₀, hi₀, hb'⟩, hrel⟩ := ih (fun i p => w j p₀ * w i p - w j p * w i p₀) c hcs fun p => by
        have e1 := h p
        have e0 := h p₀
        rw [Finset.sum_insert hj] at e1 e0
        simp only [map_sub, map_mul, mul_sub, Finset.sum_sub_distrib, mul_left_comm (c _), ← Finset.mul_sum]
        linear_combination (algebraMap A L (w j p₀)) * e1 - (algebraMap A L (w j p)) * e0
      refine ⟨fun i => if i = j then -∑ k ∈ s, b' k * w k p₀ else w j p₀ * b' i,
        ⟨i₀, Finset.mem_insert_of_mem hi₀, by simp only [ite_eq_right (eva_108 i₀ hi₀)]; exact mul_ne_zero ha hb'⟩, fun p => ?_⟩
      have e := hrel p
      simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm (b' _), ← Finset.mul_sum] at e
      have mul_vec_eq_zero_of_det_ne_zero : ∑ i ∈ s, (if i = j then -∑ k ∈ s, b' k * w k p₀ else w j p₀ * b' i) * w i p =
          w j p₀ * ∑ i ∈ s, b' i * w i p := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_right (eva_108 i hi), mul_assoc]
      dsimp only
      rw [Finset.sum_insert hj, ite_eq_left rfl, mul_vec_eq_zero_of_det_ne_zero]
      linear_combination e
    · push Not at hcs
      obtain ⟨i, hi, hci⟩ := hc
      obtain rfl : i = j := (Finset.mem_insert.1 hi).resolve_right fun h' => hci (hcs i h')
      have e0 := h p₀
      rw [Finset.sum_insert hj, Finset.sum_eq_zero fun k hk => by rw [hcs k hk, zero_mul], add_zero] at e0
      exact absurd e0 (mul_ne_zero hci fun h0 => ha (hA (h0.trans (map_zero _).symm)))


end w_arith.AbelianHeights_1
