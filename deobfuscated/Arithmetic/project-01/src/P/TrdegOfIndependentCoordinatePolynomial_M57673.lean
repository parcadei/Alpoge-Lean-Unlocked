import P.Core_M98206
import P.CoefficientDegreeCondition_M05632
import P.SumPullbackEqOfBilinearFormEq_M58490
import P.DerivationResidueSet_M93614
import P.PrimeFieldElementCondition_M46760
import P.AbsNormSpanNatCast_M27523
import P.MemRangeOfFiniteAutomorphismOrbit_M11823
import P.ExistsAlgClosedValuationExtension_M76893
import P.SubstitutionAdditionLaw_M29070
import P.ExistsBoundedReductionOfLocalBounds_M65448
import P.NsmulMemAdjointRepresentation_M72952
import P.WittCoordinateLift_M77920
import P.ComputableInv_M89167
import P.AdmissibleSubobjectAction_M57335

set_option linter.unusedSectionVars false
open Module Matrix ComplexArithmetic.K is_dependent_over_set int_106
noncomputable section
namespace finite_place_sum.K

namespace power_span

def coefficient_bound_of_algebraic_independence (b c j : ℕ) : ℕ := c / b ^ j % b

def map_tensor_action_1 (g r c j i : ℕ) : ℕ := coefficient_bound_of_algebraic_independence r (coefficient_bound_of_algebraic_independence (r ^ g * r ^ g) c j / r ^ g) i

def combine_algebra_blocks (g r c j i : ℕ) : ℕ := coefficient_bound_of_algebraic_independence r (coefficient_bound_of_algebraic_independence (r ^ g * r ^ g) c j % r ^ g) i

def admissible_weight_valuation_bound_1 (g t d j i : ℕ) : ℤ := (coefficient_bound_of_algebraic_independence (2 * t + 1) (coefficient_bound_of_algebraic_independence ((2 * t + 1) ^ g) d j) i : ℤ) - t

def admissible_polynomial_family_estimate (g r l c t d : ℕ) : List (List ℤ) := (List.range g).map fun i => (List.range g).map fun i' =>
  ((List.range l).map fun j => (r * admissible_weight_valuation_bound_1 g t d j i + map_tensor_action_1 g r c j i) * (r * admissible_weight_valuation_bound_1 g t d j i' + map_tensor_action_1 g r c j i')).sum

def commute_ad (g r l c t d : ℕ) : ℤ := ((List.range l).map fun j => ((List.range g).map fun i =>
  (map_tensor_action_1 g r c j i + 2 * r * admissible_weight_valuation_bound_1 g t d j i) * combine_algebra_blocks g r c j i).sum).sum

def residue_factors_through_zmod (ζ : Alg_100) (z : ℤ) : Alg_100 := ζ ^ z.toNat * ζ⁻¹ ^ (-z).toNat

def trdeg_of_independent_coordinate_polynomials (g : ℕ) (L : List (List ℤ)) : ℕ := ((List.range g).map fun i => (L.getD i []).getD i 0).sum.toNat

def derivation_residue_set (ζ : Alg_100) (g r l c t : ℕ) (L : List (List ℤ)) : Alg_100 :=
  ((List.range (((2 * t + 1) ^ g) ^ l)).map fun d =>
    if admissible_polynomial_family_estimate g r l c t d = L then residue_factors_through_zmod ζ (commute_ad g r l c t d) else 0).sum

def quotient_curve_label (ζ : Alg_100) (g r l N : ℕ) (L : List (List ℤ)) : List (List ℕ × Alg_100) :=
  if trdeg_of_independent_coordinate_polynomials g L ≤ N then (List.range ((r ^ g * r ^ g) ^ l)).map fun c =>
    ((List.range l).map (coefficient_bound_of_algebraic_independence (r ^ g * r ^ g) c), derivation_residue_set ζ g r l c (trdeg_of_independent_coordinate_polynomials g L) L) else []

def directional_valuation_bounds (ζ : Alg_100) (g r l N : ℕ) : List (List (List ℕ × Alg_100)) :=
  (List.range ((r ^ g * r ^ g) ^ l)).flatMap fun c => (List.range (((2 * N + 1) ^ g) ^ l)).map fun d =>
    quotient_curve_label ζ g r l N (admissible_polynomial_family_estimate g r l c N d)

section
attribute [local irreducible] Computable
variable {α : Type} [Primcodable α] {g r l c t d j i : α → ℕ} {L : α → List (List ℤ)}

@[fun_prop] theorem computable_coeff_bound_of_algebraic_independence (a : Computable r) (b : Computable c) (e : Computable j) :
    Computable fun x => coefficient_bound_of_algebraic_independence (r x) (c x) (j x) := val_166.is_integral_quotient_of_prime_tests (val_166.hol_100 b (val_166.pow a e)) a

@[fun_prop] theorem computable_tensor_action (a : Computable g) (b : Computable r) (e : Computable c) (f : Computable j)
    (h : Computable i) : Computable fun x => map_tensor_action_1 (g x) (r x) (c x) (j x) (i x) :=
  computable_coeff_bound_of_algebraic_independence b (val_166.hol_100 (computable_coeff_bound_of_algebraic_independence (val_166.mul (val_166.pow b a) (val_166.pow b a)) e f) (val_166.pow b a)) h

@[fun_prop] theorem computable_block_combination (a : Computable g) (b : Computable r) (e : Computable c) (f : Computable j)
    (h : Computable i) : Computable fun x => combine_algebra_blocks (g x) (r x) (c x) (j x) (i x) :=
  computable_coeff_bound_of_algebraic_independence b (val_166.is_integral_quotient_of_prime_tests (computable_coeff_bound_of_algebraic_independence (val_166.mul (val_166.pow b a) (val_166.pow b a)) e f) (val_166.pow b a)) h

@[fun_prop] theorem computable_weight_valuation_bound (a : Computable g) (b : Computable t) (e : Computable d) (f : Computable j)
    (h : Computable i) : Computable fun x => admissible_weight_valuation_bound_1 (g x) (t x) (d x) (j x) (i x) := by
  have k : Computable fun x => 2 * t x + 1 := val_166.add (val_166.mul (.const 2) b) (.const 1)
  exact val_166.ring_submonoid (val_166.natCast (computable_coeff_bound_of_algebraic_independence k (computable_coeff_bound_of_algebraic_independence (val_166.pow k a) e f) h)) (val_166.natCast b)

@[fun_prop] theorem computable_polynomial_estimate (a : Computable g) (b : Computable r) (e : Computable l) (f : Computable c)
    (h : Computable t) (k : Computable d) :
    Computable fun x => admissible_polynomial_family_estimate (g x) (r x) (l x) (c x) (t x) (d x) := by
  unfold admissible_polynomial_family_estimate
  fun_prop

@[fun_prop] theorem computable_ad_commutator (a : Computable g) (b : Computable r) (e : Computable l) (f : Computable c)
    (h : Computable t) (k : Computable d) :
    Computable fun x => commute_ad (g x) (r x) (l x) (c x) (t x) (d x) := by
  unfold commute_ad
  fun_prop

@[fun_prop] theorem computable_valuation_bound (a : Computable g) (b : Computable L) :
    Computable fun x => trdeg_of_independent_coordinate_polynomials (g x) (L x) := by
  unfold trdeg_of_independent_coordinate_polynomials
  fun_prop

variable [Primcodable Alg_100] [val_166.ComputableAlgebraicArithmetic] {ζ : α → Alg_100}

@[fun_prop] theorem computable_residue_factor {z : α → ℤ} (a : Computable ζ) (b : Computable z) :
    Computable fun x => residue_factors_through_zmod (ζ x) (z x) :=
  val_166.normalized_inverse_mul (val_166.computable_pow_of_computable_exponent a (val_166.induced_differential_operator b)) (val_166.computable_pow_of_computable_exponent (val_166.computable_inv a) (val_166.induced_differential_operator (val_166.computable_neg b)))

@[fun_prop] theorem computable_derivation_residue_set (z : Computable ζ) (a : Computable g) (b : Computable r) (e : Computable l)
    (f : Computable c) (h : Computable t) (k : Computable L) :
    Computable fun x => derivation_residue_set (ζ x) (g x) (r x) (l x) (c x) (t x) (L x) := by
  have u : Computable fun y : α × ℕ => admissible_polynomial_family_estimate (g y.1) (r y.1) (l y.1) (c y.1) (t y.1) y.2 := by fun_prop
  have v : Computable fun y : α × ℕ => residue_factors_through_zmod (ζ y.1) (commute_ad (g y.1) (r y.1) (l y.1) (c y.1) (t y.1) y.2) := by
    fun_prop
  exact val_166.quot_of_size_sum (val_166.map (by fun_prop) (val_166.computable_ite (val_166.computable_pred_eq u (k.comp .fst)) v (.const 0)))

@[fun_prop] theorem computable_curve_label (z : Computable ζ) (a : Computable g) (b : Computable r) (e : Computable l)
    (h : Computable t) (k : Computable L) :
    Computable fun x => quotient_curve_label (ζ x) (g x) (r x) (l x) (t x) (L x) := by
  have u : Computable fun y : α × ℕ => (List.range (l y.1)).map (coefficient_bound_of_algebraic_independence (r y.1 ^ g y.1 * r y.1 ^ g y.1) y.2) :=
    val_166.map (by fun_prop) (by fun_prop)
  have v : Computable fun y : α × ℕ =>
    derivation_residue_set (ζ y.1) (g y.1) (r y.1) (l y.1) y.2 (trdeg_of_independent_coordinate_polynomials (g y.1) (L y.1)) (L y.1) := by fun_prop
  exact val_166.computable_ite (val_166.pow_le_restrict_scalars (computable_valuation_bound a k) h) (val_166.map (by fun_prop) (u.pair v)) (.const [])

theorem computable_directional_valuation_bounds (z : Computable ζ) (a : Computable g) (b : Computable r) (e : Computable l)
    (h : Computable t) : Computable fun x => directional_valuation_bounds (ζ x) (g x) (r x) (l x) (t x) := by
  have u : Computable fun y : (α × ℕ) × ℕ => quotient_curve_label (ζ y.1.1) (g y.1.1) (r y.1.1) (l y.1.1) (t y.1.1)
    (admissible_polynomial_family_estimate (g y.1.1) (r y.1.1) (l y.1.1) y.1.2 (t y.1.1) y.2) := by fun_prop
  exact val_166.com_100 (by fun_prop) (val_166.map (by fun_prop) u)

end

theorem map_range_eq_of_fn {β : Type} {n : ℕ} {f : Fin n → β} {h : ℕ → β} (e : ∀ i : Fin n, h i = f i) :
    (List.range n).map h = List.ofFn f :=
  List.ext_getElem (by simp) fun i a _ => by simpa using e ⟨i, by simpa using a⟩

theorem sum_range_map_eq_sum_fin {β : Type} [AddCommMonoid β] {n : ℕ} {f : Fin n → β} {h : ℕ → β}
    (e : ∀ i : Fin n, h i = f i) : ((List.range n).map h).sum = ∑ i, f i := by
  rw [map_range_eq_of_fn e, List.sum_ofFn]

variable {g r l t : ℕ}

def e721402 (g r l : ℕ) : Fin ((r ^ g * r ^ g) ^ l) ≃ (Fin l → FiniteRelationWitnesses (Fin g) r) :=
  finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => (reindex_sigma_of_admissible g r).symm)

theorem algebra_block_coordinates (c : Fin ((r ^ g * r ^ g) ^ l)) (j : Fin l) :
    coefficient_bound_of_algebraic_independence (r ^ g * r ^ g) c j = reindex_sigma_of_admissible g r (e721402 g r l c j) ∧
      ∀ i : Fin g, map_tensor_action_1 g r c j i = (e721402 g r l c j).1 i ∧ combine_algebra_blocks g r c j i = (e721402 g r l c j).2 i := by
  refine ⟨by simp [e721402, coefficient_bound_of_algebraic_independence], fun i => ⟨rfl, rfl⟩⟩

def lie_generators_eq_smul (g t l : ℕ) (d : Fin (((2 * t + 1) ^ g) ^ l)) (j : Fin l) (i : Fin g) : ℤ := admissible_weight_valuation_bound_1 g t d j i

def uniform_arithmetic_bounds (g l : ℕ) (t : ℤ) : Finset (Fin l → Fin g → ℤ) :=
  Fintype.piFinset fun _ : Fin l => Fintype.piFinset fun _ : Fin g => Finset.Icc (-t) t

theorem arithmetic_bounds_range : Function.Injective (lie_generators_eq_smul g t l) ∧ ∀ f, f ∈ uniform_arithmetic_bounds g l t ↔ ∃ d, lie_generators_eq_smul g t l d = f := by
  let E : Fin (((2 * t + 1) ^ g) ^ l) ≃ (Fin l → Fin g → Fin (2 * t + 1)) :=
    finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => finFunctionFinEquiv.symm)
  have e (d j i) : lie_generators_eq_smul g t l d j i = (E d j i : ℤ) - t := rfl
  refine ⟨fun d d' h => E.injective (funext fun j => funext fun i => Fin.ext ?_), fun f => ⟨fun m => ?_, ?_⟩⟩
  · have := congrFun (congrFun h j) i
    rw [e, e] at this
    omega
  · simp only [uniform_arithmetic_bounds, Fintype.mem_piFinset, Finset.mem_Icc] at m
    refine ⟨E.symm fun j i => ⟨(f j i + t).toNat, by have := m j i; omega⟩, funext fun j => funext fun i => ?_⟩
    rw [e, E.apply_symm_apply]
    have := m j i
    dsimp only
    omega
  · rintro ⟨d, rfl⟩
    simp only [uniform_arithmetic_bounds, Fintype.mem_piFinset, Finset.mem_Icc, e]
    intro j i
    have := (E d j i).2
    omega

def period_embedding_of_projective_criterion (M : Fin g → Fin g → ℤ) : List (List ℤ) := List.ofFn fun i => List.ofFn (M i)

theorem period_embedding_injective : Function.Injective (period_embedding_of_projective_criterion (g := g)) := fun _ _ h =>
  funext fun i => List.ofFn_injective (congrFun (List.ofFn_injective h) i)

theorem height_period_embedding_eq_trace (M : Fin g → Fin g → ℤ) : trdeg_of_independent_coordinate_polynomials g (period_embedding_of_projective_criterion M) = (∑ i, M i i).toNat :=
  congrArg Int.toNat (sum_range_map_eq_sum_fin fun i => by simp [period_embedding_of_projective_criterion])

theorem inner_product_matrix_criterion (c : Fin ((r ^ g * r ^ g) ^ l)) (d : Fin (((2 * t + 1) ^ g) ^ l)) :
    admissible_polynomial_family_estimate g r l c t d = period_embedding_of_projective_criterion (sum_100 (e721402 g r l c) (lie_generators_eq_smul g t l d)) :=
  map_range_eq_of_fn fun i => map_range_eq_of_fn fun i' => sum_range_map_eq_sum_fin fun j => by
    rw [((algebra_block_coordinates c j).2 i).1, ((algebra_block_coordinates c j).2 i').1]
    rfl

variable {k : Type} [Field k] (e : Alg_100 →+* k) (ζ : Alg_100)

theorem arithmetic_index_eq_add (z : ℤ) : e (residue_factors_through_zmod ζ z) = e ζ ^ z := by
  rw [residue_factors_through_zmod, map_mul, map_pow, map_pow, map_inv₀]
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg <;> simp

theorem linear_map_eq_on_root_span (c : Fin ((r ^ g * r ^ g) ^ l)) {M : Fin g → Fin g → ℤ} (h : ∑ i, M i i = t) :
    e (derivation_residue_set ζ g r l c t (period_embedding_of_projective_criterion M)) = row (e721402 g r l c) (e ζ) M := by
  rw [row, h, Finset.sum_filter, derivation_residue_set, sum_range_map_eq_sum_fin (f := fun d => _) fun _ => rfl, map_sum]
  refine Finset.sum_bij (fun d _ => lie_generators_eq_smul g t l d) (fun d _ => (arithmetic_bounds_range.2 _).2 ⟨d, rfl⟩)
    (fun _ _ _ _ h => arithmetic_bounds_range.1 h) (fun f m => ((arithmetic_bounds_range.2 f).1 m).imp fun d h => ⟨Finset.mem_univ _, h⟩)
    fun d _ => ?_
  rw [inner_product_matrix_criterion, apply_ite e, map_zero, arithmetic_index_eq_add]
  refine if_congr period_embedding_injective.eq_iff (congrArg (e ζ ^ ·) ?_) rfl
  exact sum_range_map_eq_sum_fin fun j => sum_range_map_eq_sum_fin fun i => by
    rw [((algebra_block_coordinates c j).2 i).1, ((algebra_block_coordinates c j).2 i).2]
    rfl

theorem relation_sum_vanishes_iff (N : ℕ) (x : List ℕ → k) {M : Fin g → Fin g → ℤ} (h : 0 ≤ ∑ i, M i i) :
    ((quotient_curve_label ζ g r l N (period_embedding_of_projective_criterion M)).map fun t => x t.1 * e t.2).sum = 0 ↔ ((∑ i, M i i).toNat ≤ N →
      ∑ m : Fin l → FiniteRelationWitnesses (Fin g) r, x (List.ofFn fun j => reindex_sigma_of_admissible g r (m j)) * row m (e ζ) M = 0) := by
  rw [quotient_curve_label, height_period_embedding_eq_trace]
  split_ifs with c
  · rw [List.map_map, ← (e721402 g r l).sum_comp, imp_iff_right c]
    refine Eq.congr_left (sum_range_map_eq_sum_fin fun c => ?_)
    rw [← linear_map_eq_on_root_span e ζ c (Int.toNat_of_nonneg h).symm, ← map_range_eq_of_fn fun j => (algebra_block_coordinates c j).1]
    rfl
  · simp [c]

theorem diagonal_relation_sum_nonnegative (m : Fin l → FiniteRelationWitnesses (Fin g) r) (f : Fin l → Fin g → ℤ) : 0 ≤ ∑ i, sum_100 m f i i :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

end power_span

open power_span in
theorem exists_computable_relation_list [Primcodable Alg_100] [val_166.ComputableAlgebraicArithmetic] :
    ∃ A : (Alg_100 × ℕ × ℕ) × ℕ × ℕ → List (List (List ℕ × Alg_100)), Computable A ∧
      ∀ (ζ : Alg_100) (g r l N : ℕ) (k : Type) [Field k] (e : Alg_100 →+* k) (x : List ℕ → k),
        (∀ w ∈ A ((ζ, g, r), l, N), (w.map fun t => x t.1 * e t.2).sum = 0) ↔
        ∀ M : Fin g → Fin g → ℤ, (∑ i, M i i).toNat ≤ N →
          ∑ m : Fin l → FiniteRelationWitnesses (Fin g) r, x (List.ofFn fun j => reindex_sigma_of_admissible g r (m j)) * row m (e ζ) M = 0 := by
  refine ⟨fun p => directional_valuation_bounds p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2, computable_directional_valuation_bounds (val_166.exists_level_three_translate .fst) (val_166.exists_level_three_translate (val_166.snd .fst))
    (val_166.snd (val_166.snd .fst)) (val_166.exists_level_three_translate .snd) (val_166.snd .snd), fun ζ g r l N k _ e x => ?_⟩
  simp only [directional_valuation_bounds, List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨fun h M b => ?_, ?_⟩
  · by_contra n
    obtain ⟨m, -, n'⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
    obtain ⟨f, u, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul n')
    obtain ⟨u, rfl⟩ := Finset.mem_filter.1 u
    obtain ⟨c, rfl⟩ := (e721402 g r l).surjective m
    obtain ⟨d, rfl⟩ := ((arithmetic_bounds_range (t := N)).2 f).1 (by
      simp only [uniform_arithmetic_bounds, Fintype.mem_piFinset, Finset.mem_Icc] at u ⊢
      intro j i
      have := u j i
      omega)
    exact n ((relation_sum_vanishes_iff e ζ N x (diagonal_relation_sum_nonnegative _ _)).1 (h _ ⟨c, c.2, d, d.2, by rw [inner_product_matrix_criterion]⟩) b)
  · rintro h _ ⟨c, a, d, b, rfl⟩
    rw [inner_product_matrix_criterion ⟨c, a⟩ ⟨d, b⟩]
    exact (relation_sum_vanishes_iff e ζ N x (diagonal_relation_sum_nonnegative _ _)).2 (h _)

end finite_place_sum.K

end
