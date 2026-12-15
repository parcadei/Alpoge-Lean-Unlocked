module

public import P.Core_M98568
import P.ArithmeticAction_M19421
import P.DisjointAverageNormDistBounds_M17866
import P.ExistsBoundedCounterexampleCondition_M59466

@[expose] public section

open Filter
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace Ari_102.PrimeLocalAnalysis

section Digits
variable (p : ℕ)
def dist_le_of_rare_residue_error (j : ℕ) {q : ℕ} (x : ZMod q) : ZMod (p ^ j) := (x.val : ZMod (p ^ j))
def admissible_ray_of_local_bounds (i : ℕ) {q : ℕ} (x : ZMod q) : ZMod p := ((x.val / p ^ i : ℕ) : ZMod p)
def reduce_prime_power (j : ℕ) (x : ZMod (p ^ (j + 1))) : ZMod (p ^ j) := ((x.val / p : ℕ) : ZMod (p ^ j))
def up (j : ℕ) (x : ZMod (p ^ j)) : ZMod (p ^ (j + 1)) := ((p * x.val : ℕ) : ZMod (p ^ (j + 1)))
variable {p} [Fact p.Prime]
private theorem residue_reduction_eq_cast {j n : ℕ} (h : j ≤ n) (x : ZMod (p ^ n)) :
    dist_le_of_rare_residue_error p j x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j)) x := by
  rw [dist_le_of_rare_residue_error, ZMod.natCast_val, ZMod.castHom_apply]
private theorem localized_indicator_weight_sub_eq : 0 < p := (Fact.out : p.Prime).pos
private theorem residue_reduction_nat_cast {j n : ℕ} (h : j ≤ n) (v : ℕ) : dist_le_of_rare_residue_error p j (v : ZMod (p ^ n)) = v := by
  rw [residue_reduction_eq_cast h, map_natCast]
private theorem exists_residue_error_multiple (j : ℕ) {q : ℕ} (x : ZMod q) : (dist_le_of_rare_residue_error p j x).val = x.val % p ^ j := ZMod.val_natCast _ _
private theorem prime_digit_val (i : ℕ) {q : ℕ} (x : ZMod q) : (admissible_ray_of_local_bounds p i x).val = x.val / p ^ i % p := ZMod.val_natCast _ _
private theorem reduce_prime_power_val (j : ℕ) (x : ZMod (p ^ (j + 1))) : (reduce_prime_power p j x).val = x.val / p :=
  ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact x.val_lt))
private theorem digit_nat_cast {i n : ℕ} (h : i < n) (v : ℕ) : admissible_ray_of_local_bounds p i (v : ZMod (p ^ n)) = (v / p ^ i : ℕ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [admissible_ray_of_local_bounds, ZMod.val_natCast, add_assoc, pow_add, Nat.mod_mul_right_div_self, ZMod.natCast_eq_natCast_iff',
    Nat.mod_mod_of_dvd _ (dvd_pow_self p k.succ_ne_zero)]
private theorem reduce_prime_power_nat_cast (j v : ℕ) : reduce_prime_power p j (v : ZMod (p ^ (j + 1))) = (v / p : ℕ) := by
  rw [reduce_prime_power, ZMod.val_natCast, pow_succ', Nat.mod_mul_right_div_self, ZMod.natCast_mod]
private def reduce_prime_power_mod_prime (p n : ℕ) : ZMod (p ^ (n + 1)) →+* ZMod p := ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p)
private theorem ray_zero_eq_cast {n : ℕ} (x : ZMod (p ^ (n + 1))) : admissible_ray_of_local_bounds p 0 x = reduce_prime_power_mod_prime p n x := by
  rw [admissible_ray_of_local_bounds, pow_zero, Nat.div_one, ZMod.natCast_val, reduce_prime_power_mod_prime, ZMod.castHom_apply]
private theorem precomp_bijective_preserves_fiber_condition {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] {e : Γ → Δ} {f : Δ → Θ}
    (he : Function.Bijective e) (hf : padic_coefficient_condition f) : padic_coefficient_condition fun a => f (e a) := fun c => by
  rw [Fintype.card_of_bijective he, ← hf c]
  exact congrArg (· * _) (Nat.card_congr ((Equiv.ofBijective e he).subtypeEquiv fun _ => Iff.rfl))
private theorem digit_and_quotient_injective (j : ℕ) :
    Function.Injective fun x : ZMod (p ^ (j + 1)) => (admissible_ray_of_local_bounds p 0 x, reduce_prime_power p j x) := fun x y h => by
  have low := congrArg (fun z => z.1.val) h
  have high := congrArg (fun z => z.2.val) h
  simp only [prime_digit_val, reduce_prime_power_val, pow_zero, Nat.div_one] at low high
  exact ZMod.val_injective _ (by rw [← Nat.div_add_mod x.val p, low, high, Nat.div_add_mod])
theorem residue_reduction_add {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) : dist_le_of_rare_residue_error p j (x + y) = dist_le_of_rare_residue_error p j x + dist_le_of_rare_residue_error p j y := by
  rw [residue_reduction_eq_cast h, residue_reduction_eq_cast h, residue_reduction_eq_cast h, map_add]
theorem reduce_prime_pow_mul {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) : dist_le_of_rare_residue_error p j (x * y) = dist_le_of_rare_residue_error p j x * dist_le_of_rare_residue_error p j y := by
  rw [residue_reduction_eq_cast h, residue_reduction_eq_cast h, residue_reduction_eq_cast h, map_mul]
theorem prime_power_reduction_eq_cast_hom {j n : ℕ} (h : j ≤ n) (x : ZMod (p ^ n)) :
    dist_le_of_rare_residue_error p j x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j)) x := residue_reduction_eq_cast h x
theorem residue_comp_self {n : ℕ} (x : ZMod (p ^ n)) : dist_le_of_rare_residue_error p n x = x := ZMod.natCast_zmod_val x
set_option linter.unusedVariables false in
theorem residue_residue {i j n : ℕ} (h : i ≤ j) (h' : j ≤ n) (x : ZMod (p ^ n)) : dist_le_of_rare_residue_error p i (dist_le_of_rare_residue_error p j x) = dist_le_of_rare_residue_error p i x :=
  residue_reduction_nat_cast h _
theorem witt_reduction_eq_iff {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) :
    dist_le_of_rare_residue_error p j x = dist_le_of_rare_residue_error p j y ↔ (p : ZMod (p ^ n)) ^ j ∣ x - y := by
  rw [residue_reduction_eq_cast h, residue_reduction_eq_cast h, ← sub_eq_zero, ← map_sub]
  refine ⟨fun zero => ?_, fun ⟨c, hc⟩ => ?_⟩
  · rw [← residue_reduction_eq_cast h, dist_le_of_rare_residue_error, ZMod.natCast_eq_zero_iff] at zero
    simpa using Nat.cast_dvd_cast (α := ZMod (p ^ n)) zero
  · rw [hc, map_mul, ← Nat.cast_pow, map_natCast, ZMod.natCast_self, zero_mul]
theorem is_unit_residue_reduction {j n : ℕ} (h : j ≤ n) {x : ZMod (p ^ n)} (hx : IsUnit x) : IsUnit (dist_le_of_rare_residue_error p j x) := by
  rw [residue_reduction_eq_cast h]
  exact hx.map _
theorem is_unit_iff_reduction_ne_zero {n : ℕ} (x : ZMod (p ^ (n + 1))) : IsUnit x ↔ admissible_ray_of_local_bounds p 0 x ≠ 0 := by
  rw [admissible_ray_of_local_bounds, pow_zero, Nat.div_one, Ne, ZMod.natCast_eq_zero_iff, ← (Fact.out : p.Prime).coprime_iff_not_dvd,
    Nat.coprime_comm, ← Nat.coprime_pow_right_iff n.succ_pos, ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
set_option linter.unusedVariables false in
theorem ray_truncate_of_lt {i j n : ℕ} (h : i < j) (h' : j ≤ n) (x : ZMod (p ^ n)) : admissible_ray_of_local_bounds p i (dist_le_of_rare_residue_error p j x) = admissible_ray_of_local_bounds p i x :=
  digit_nat_cast h _
theorem residue_digit_reduce_prime_power (i j : ℕ) (x : ZMod (p ^ (j + 1))) : admissible_ray_of_local_bounds p i (reduce_prime_power p j x) = admissible_ray_of_local_bounds p (i + 1) x := by
  rw [admissible_ray_of_local_bounds, reduce_prime_power_val, Nat.div_div_eq_div_mul, ← pow_succ', admissible_ray_of_local_bounds]
theorem residue_digit_zero_add {n : ℕ} (x y : ZMod (p ^ (n + 1))) : admissible_ray_of_local_bounds p 0 (x + y) = admissible_ray_of_local_bounds p 0 x + admissible_ray_of_local_bounds p 0 y := by
  simp only [ray_zero_eq_cast, map_add]
theorem residue_zero_mul {n : ℕ} (x y : ZMod (p ^ (n + 1))) : admissible_ray_of_local_bounds p 0 (x * y) = admissible_ray_of_local_bounds p 0 x * admissible_ray_of_local_bounds p 0 y := by
  simp only [ray_zero_eq_cast, map_mul]
theorem residue_map_of_le {j n : ℕ} (h : j ≤ n) : padic_coefficient_condition (dist_le_of_rare_residue_error p j : ZMod (p ^ n) → _) := by
  rw [funext (residue_reduction_eq_cast h)]
  exact prime_condition_of_surjective (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j))).toAddMonoidHom
    (ZMod.castHom_surjective (pow_dvd_pow p h))
private theorem prime_power_digit_map_injective (n : ℕ) :
    Function.Injective fun (x : ZMod (p ^ n)) (i : Fin n) => admissible_ray_of_local_bounds p i x := by
  induction n with
  | zero => exact fun x y _ => Subsingleton.elim (α := ZMod 1) x y
  | succ n ih =>
    refine fun x y h => digit_and_quotient_injective n (Prod.ext (congrFun h 0) (ih (funext fun i => ?_)))
    simpa only [residue_digit_reduce_prime_power, Fin.val_succ] using congrFun h i.succ
private theorem digits_bijective (n : ℕ) : Function.Bijective fun (x : ZMod (p ^ n)) (i : Fin n) => admissible_ray_of_local_bounds p i x :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨prime_power_digit_map_injective n, by simp⟩
private theorem digit_and_quotient_bijective (j : ℕ) :
    Function.Bijective fun x : ZMod (p ^ (j + 1)) => (admissible_ray_of_local_bounds p 0 x, reduce_prime_power p j x) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨digit_and_quotient_injective j, by simp [pow_succ']⟩
theorem admissible_ray_prime_power {i n : ℕ} (h : i < n) : padic_coefficient_condition (admissible_ray_of_local_bounds p i : ZMod (p ^ n) → _) :=
  (precomp_bijective_preserves_fiber_condition (digits_bijective n)
    (prime_condition_of_surjective (Pi.evalAddMonoidHom (fun _ : Fin n => ZMod p) ⟨i, h⟩) (Function.surjective_eval _)) :)
theorem padic_condition_reduce_prime_power (j : ℕ) : padic_coefficient_condition (reduce_prime_power p j) :=
  (precomp_bijective_preserves_fiber_condition (digit_and_quotient_bijective j)
    (prime_condition_of_surjective (AddMonoidHom.snd (ZMod p) (ZMod (p ^ j))) Prod.snd_surjective) :)
theorem residue_digits_bijective (n : ℕ) : Function.Bijective fun (x : ZMod (p ^ n)) (i : Fin n) => admissible_ray_of_local_bounds p i x :=
  digits_bijective n
theorem bijective_residue_digit_split (j : ℕ) : Function.Bijective fun x : ZMod (p ^ (j + 1)) => (admissible_ray_of_local_bounds p 0 x, reduce_prime_power p j x) :=
  digit_and_quotient_bijective j
theorem residue_add_carry (j : ℕ) : ∃ κ : ZMod p → ZMod p → ZMod (p ^ j), ∀ x y : ZMod (p ^ (j + 1)),
    reduce_prime_power p j (x + y) = reduce_prime_power p j x + reduce_prime_power p j y + κ (admissible_ray_of_local_bounds p 0 x) (admissible_ray_of_local_bounds p 0 y) := by
  refine ⟨fun a b => ((a.val + b.val) / p : ℕ), fun x y => ?_⟩
  have split : x.val + y.val = p * (x.val / p + y.val / p) + (x.val % p + y.val % p) := by
    rw [mul_add, add_add_add_comm, Nat.div_add_mod, Nat.div_add_mod]
  have cast : x + y = (x.val + y.val : ℕ) := by simp
  rw [cast, reduce_prime_power_nat_cast, split, Nat.mul_add_div localized_indicator_weight_sub_eq]
  simp [reduce_prime_power, prime_digit_val]
theorem reduce_prime_power_mul (j : ℕ) (β : ZMod (p ^ (j + 1))) : ∃ κ : ZMod p → ZMod (p ^ j), ∀ x,
    reduce_prime_power p j (β * x) = dist_le_of_rare_residue_error p j β * reduce_prime_power p j x + κ (admissible_ray_of_local_bounds p 0 x) := by
  refine ⟨fun a => (β.val * a.val / p : ℕ), fun x => ?_⟩
  have split : β.val * x.val = p * (β.val * (x.val / p)) + β.val * (x.val % p) := by
    rw [mul_left_comm, ← mul_add, Nat.div_add_mod]
  have cast : β * x = (β.val * x.val : ℕ) := by simp
  rw [cast, reduce_prime_power_nat_cast, split, Nat.mul_add_div localized_indicator_weight_sub_eq, Nat.cast_add, Nat.cast_mul]
  simp only [dist_le_of_rare_residue_error, reduce_prime_power, prime_digit_val, pow_zero, Nat.div_one]
theorem base_residue_add_up (j : ℕ) (x : ZMod (p ^ (j + 1))) (y : ZMod (p ^ j)) :
    reduce_prime_power p j (x + up p j y) = reduce_prime_power p j x + y ∧ admissible_ray_of_local_bounds p 0 (x + up p j y) = admissible_ray_of_local_bounds p 0 x := by
  have cast : x + up p j y = (x.val + p * y.val : ℕ) := by rw [up, Nat.cast_add, ZMod.natCast_zmod_val]
  constructor
  · rw [cast, reduce_prime_power_nat_cast, Nat.add_mul_div_left _ _ localized_indicator_weight_sub_eq, Nat.cast_add, ZMod.natCast_zmod_val, reduce_prime_power]
  · rw [cast, digit_nat_cast j.succ_pos]
    simp [admissible_ray_of_local_bounds]
theorem up_reduce_eq_prime_mul (j : ℕ) (x : ZMod (p ^ (j + 1))) : up p j (dist_le_of_rare_residue_error p j x) = p * x := by
  rw [up, exists_residue_error_multiple, ← Nat.mul_mod_mul_left, ← pow_succ', ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]
theorem digit_sum_product {σ : Type} [Fintype σ] {n i : ℕ} (hi : i < n + 1) (a : σ → ZMod (p ^ (n + 1))) :
    ∃ κ : (σ → ZMod (p ^ i)) → ZMod p, ∀ x : σ → ZMod (p ^ (n + 1)),
      admissible_ray_of_local_bounds p i (∑ α, a α * x α) = ∑ α, admissible_ray_of_local_bounds p 0 (a α) * admissible_ray_of_local_bounds p i (x α) + κ fun α => dist_le_of_rare_residue_error p i (x α) := by
  refine ⟨fun r => ((∑ α, (a α).val * (r α).val) / p ^ i : ℕ), fun x => ?_⟩
  have split : ∑ α, (a α).val * (x α).val =
      p ^ i * ∑ α, (a α).val * ((x α).val / p ^ i) + ∑ α, (a α).val * ((x α).val % p ^ i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => by rw [mul_left_comm, ← mul_add, Nat.div_add_mod]
  have cast : ∑ α, a α * x α = (∑ α, (a α).val * (x α).val : ℕ) := by simp
  rw [cast, digit_nat_cast hi, split, Nat.mul_add_div (pow_pos localized_indicator_weight_sub_eq i), Nat.cast_add, Nat.cast_sum]
  simp only [exists_residue_error_multiple, admissible_ray_of_local_bounds, Nat.cast_mul, pow_zero, Nat.div_one]
end Digits

section DifferentialExactness
def finitary_linear_group (R : Type) [CommRing R] : Subgroup ((ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) where
  carrier := {g | ∀ᶠ n in atTop, g (Finsupp.single n 1) = Finsupp.single n 1}
  mul_mem' {g h} hg hh := (hg.and hh).mono fun n hn => by
    rw [LinearEquiv.mul_apply, hn.2, hn.1]
  one_mem' := Eventually.of_forall fun _ => rfl
  inv_mem' {g} hg := hg.mono fun n hn => by
    conv_lhs => rw [← hn]
    exact g.symm_apply_apply _
def finitary_linear_group.GeneratedFunctionAlgebra {R : Type} [CommRing R] (g : finitary_linear_group R) (n : ℕ) : Prop :=
  (∀ l, n ≤ l → g.1 (Finsupp.single l 1) = Finsupp.single l 1) ∧
    ∀ l < n, (g.1 (Finsupp.single l 1)).support ⊆ Finset.range n
theorem finitary_linear_group.eventually_finitary_condition {R : Type} [CommRing R] (g : finitary_linear_group R) : ∀ᶠ n in atTop, finitary_linear_group.GeneratedFunctionAlgebra g n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
  let T := (Finset.range N).biUnion fun l => (g.1 (Finsupp.single l 1)).support
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (T.sup id)] with n nonproportional_of_distinct_unit_residues exi_138
  refine ⟨fun l hl => hN l (nonproportional_of_distinct_unit_residues.trans hl), fun l hl k hk => Finset.mem_range.2 ?_⟩
  rcases lt_or_ge l N with mab_100 | fixed
  · exact (Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨l, Finset.mem_range.2 mab_100, hk⟩)).trans_lt exi_138
  · rw [hN l fixed] at hk
    exact Finset.mem_singleton.1 (Finsupp.support_single_subset hk) ▸ hl
variable (q : ℕ) (ι : ℕ ↪ ℕ)
def gram_form_eq_quadratic_of_sum (a : ℕ →₀ ZMod q) : characteristic_locus → ZMod q := fun ω => a.sum fun l c => c * exists_geometric_bound_of_generators q (ι l) ω
def prime_measure_indices (n : ℕ) : Finset prime_measure_index := (Finset.range n).image fun l => sum_sq_norm_inner_matrix_mul_vec_eq q (ι l)
private theorem renaming_of_arithmetic_action (hq : 2 ≤ q) {g : finitary_linear_group (ZMod q)} {n : ℕ} (h : finitary_linear_group.GeneratedFunctionAlgebra g n) :
    Renaming (ResidueLinearAlgebra_2.arithmeticAction_1 ι hq g.1) (prime_measure_indices q ι n) :=
  ResidueLinearAlgebra_2.permutation_fixed_coordinates ι hq (ResidueLinearAlgebra_2.eval_arithmetic_action_1 ι hq g.1) (fun ω _ => ResidueLinearAlgebra_2.inverse_action_fixed_off_range ι hq g.1 ω)
    (fun l hl => h.1 l (by simpa using hl)) fun l hl => h.2 l (Finset.mem_range.1 hl)
theorem exists_ideal_character_1 : ∃ ρ : finitary_linear_group (ZMod q) →* residue_coordinate_space, 2 ≤ q → ∀ g, (∀ a, prime_power_lift_condition_reindex (ρ g) (gram_form_eq_quadratic_of_sum q ι a) = gram_form_eq_quadratic_of_sum q ι (g.1 a)) ∧
    ∀ n, finitary_linear_group.GeneratedFunctionAlgebra g n → Renaming (ρ g).1 (prime_measure_indices q ι n) := by
  by_cases hq : 2 ≤ q
  · refine ⟨((ResidueLinearAlgebra_2.arithmeticAction_1 ι hq).comp (finitary_linear_group (ZMod q)).subtype).codRestrict (configuration_permutation_subgroup prime_measure_index) fun g => ?_,
      fun _ g => ⟨fun a => funext fun ω => ResidueLinearAlgebra_2.eval_arithmetic_action_1 ι hq g.1 ω a, fun n => renaming_of_arithmetic_action q ι hq⟩⟩
    obtain ⟨n, hn⟩ := (finitary_linear_group.eventually_finitary_condition g).exists
    exact ⟨_, renaming_of_arithmetic_action q ι hq hn⟩
  · exact ⟨1, fun h => (hq h).elim⟩
def lie_representation_of_adjoint_generation : finitary_linear_group (ZMod q) →* residue_coordinate_space := (exists_ideal_character_1 q ι).choose
variable {q}
theorem residue_coordinate_equivariance (hq : 2 ≤ q) (g : finitary_linear_group (ZMod q)) (a) : prime_power_lift_condition_reindex (lie_representation_of_adjoint_generation q ι g) (gram_form_eq_quadratic_of_sum q ι a) = gram_form_eq_quadratic_of_sum q ι (g.1 a) :=
  ((exists_ideal_character_1 q ι).choose_spec hq g).1 a
theorem renaming_of_generated_algebra (hq : 2 ≤ q) {g : finitary_linear_group (ZMod q)} {n} (h : finitary_linear_group.GeneratedFunctionAlgebra g n) : Renaming (lie_representation_of_adjoint_generation q ι g).1 (prime_measure_indices q ι n) :=
  ((exists_ideal_character_1 q ι).choose_spec hq g).2 n h
theorem gram_single_eq (l : ℕ) : gram_form_eq_quadratic_of_sum q ι (Finsupp.single l 1) = exists_geometric_bound_of_generators q (ι l) :=
  funext fun ω => ResidueLinearAlgebra_2.eval_single_witt_coordinate ι ω l
theorem form_add_period (a b) : gram_form_eq_quadratic_of_sum q ι (a + b) = fun ω => gram_form_eq_quadratic_of_sum q ι a ω + gram_form_eq_quadratic_of_sum q ι b ω :=
  funext fun ω => (ResidueLinearAlgebra_2.ev q ι ω).map_add a b
theorem gram_form_smul (c : ZMod q) (a) : gram_form_eq_quadratic_of_sum q ι (c • a) = fun ω => c * gram_form_eq_quadratic_of_sum q ι a ω :=
  funext fun ω => (ResidueLinearAlgebra_2.ev q ι ω).map_smul c a
theorem depends_on_of_support_subset_range {a : ℕ →₀ ZMod q} {n : ℕ} (h : a.support ⊆ Finset.range n) :
    DependsOn (gram_form_eq_quadratic_of_sum q ι a) (prime_measure_indices q ι n : Set prime_measure_index) :=
  fun _ _ agree => ResidueLinearAlgebra_2.ev_eq_of_truncate_eq ι fun _ hl => agree _ (Finset.mem_image_of_mem _ (h hl))
theorem weighted_indices_spec (hq : 2 ≤ q) (n : ℕ) : (FilteredNilpotentGenerators.extract_weighted_indices (prime_measure_indices q ι n)).Is fun ω (l : Fin n) => exists_geometric_bound_of_generators q (ι l) ω := by
  refine Setoid.ext fun ω ω' => ⟨fun h => funext fun ⟨m, hm⟩ => ?_, fun h => funext fun l => ?_⟩
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hm
    exact (ResidueLinearAlgebra_2.coordinate_eq_iff hq).1 (congrFun h ⟨l, Finset.mem_range.1 hl⟩)
  · exact (ResidueLinearAlgebra_2.coordinate_eq_iff hq).2 (congrFun h ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.2 l.2)⟩)
theorem lie_representation_support_bound (hq : 2 ≤ q) {g : finitary_linear_group (ZMod q)} {s : Finset ℕ}
    (h : ∀ l ∉ s, g.1 (Finsupp.single l 1) = Finsupp.single l 1) :
    Renaming (lie_representation_of_adjoint_generation q ι g).1 (s.image (fun l => sum_sq_norm_inner_matrix_mul_vec_eq q (ι l)) ∪
      (s.biUnion fun l => (g.1 (Finsupp.single l 1)).support).image fun l => sum_sq_norm_inner_matrix_mul_vec_eq q (ι l)) := by
  obtain ⟨n, hn⟩ := (finitary_linear_group.eventually_finitary_condition g).exists
  rw [← Finset.image_union]
  refine ResidueLinearAlgebra_2.permutation_fixed_coordinates ι hq (fun ω a => congrFun (residue_coordinate_equivariance ι hq g a) ω) (fun ω m hm => ?_)
    (fun l hl => h l fun hs => hl (Finset.mem_union_left _ hs)) fun l hl => ?_
  · refine congrFun ((renaming_of_generated_algebra ι hq hn).exi_104.1 ω) ⟨m, fun mem => ?_⟩
    obtain ⟨l, -, e⟩ := Finset.mem_image.1 mem
    exact hm l e
  · by_cases hs : l ∈ s
    · exact fun k hk => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨l, hs, hk⟩)
    · rw [h l hs]
      exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hl)
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
def reduce_finsupp_mod_prime (a : ℕ →₀ ZMod (p ^ (n + 1))) : ℕ →₀ ZMod p := a.mapRange (admissible_ray_of_local_bounds p 0) (by simp [admissible_ray_of_local_bounds])
private theorem prime_reduction_compatibility_1 (a : ℕ →₀ ZMod (p ^ (n + 1))) : reduce_finsupp_mod_prime a = ResidueLinearAlgebra_2.disjoint_average_norm_dist_bounds (reduce_prime_power_mod_prime p n) a :=
  Finsupp.ext fun l => ray_zero_eq_cast (a l)
private theorem prime_dvd_of_zero_digit {x : ZMod (p ^ (n + 1))} (h : admissible_ray_of_local_bounds p 0 x = 0) : (p : ZMod (p ^ (n + 1))) ∣ x := by
  rw [admissible_ray_of_local_bounds, pow_zero, Nat.div_one, ZMod.natCast_eq_zero_iff] at h
  simpa using Nat.cast_dvd_cast (α := ZMod (p ^ (n + 1))) h
private def wronskian_bounds_of_group_data (p n : ℕ) [Fact p.Prime] : ResidueLinearAlgebra_2.WronskianValuationBounds (reduce_prime_power_mod_prime p n) where
  sec c := c.val
  independence_identity := by simp
  const_mul_map_mem_section := by rw [ZMod.val_one, Nat.cast_one]
  map_section c := by rw [map_natCast, ZMod.natCast_zmod_val]
  π := p
  nil := ⟨n + 1, by rw [← Nat.cast_pow, ZMod.natCast_self]⟩
  dvd x h := prime_dvd_of_zero_digit ((ray_zero_eq_cast x).trans h)
theorem exists_surjective_reduction_mod_prime : ∃ b : finitary_linear_group (ZMod (p ^ (n + 1))) →* finitary_linear_group (ZMod p), Function.Surjective b ∧
    (∀ g a, (b g).1 (reduce_finsupp_mod_prime a) = reduce_finsupp_mod_prime (g.1 a)) ∧ ∀ h m, finitary_linear_group.GeneratedFunctionAlgebra h m → ∃ g, b g = h ∧ finitary_linear_group.GeneratedFunctionAlgebra g m := by
  let b : finitary_linear_group (ZMod (p ^ (n + 1))) →* finitary_linear_group (ZMod p) :=
    { toFun g := ⟨ResidueLinearAlgebra_2.extend_finsupp_equiv (reduce_prime_power_mod_prime p n) g.1, g.2.mono fun l hl => by
        rw [ResidueLinearAlgebra_2.extend_finsupp_equiv_apply, ResidueLinearAlgebra_2.extend_finsupp_end_single, LinearEquiv.coe_coe, hl, ResidueLinearAlgebra_2.map_finsupp_single, map_one]⟩
      map_one' := Subtype.ext (LinearEquiv.toLinearMap_injective (ResidueLinearAlgebra_2.extend_finsupp_end_one _))
      map_mul' g h := Subtype.ext (LinearEquiv.toLinearMap_injective (ResidueLinearAlgebra_2.extend_finsupp_end_mul _ g.1.toLinearMap h.1.toLinearMap)) }
  have lift : ∀ h, ∃ g, b g = h ∧ ∀ m, finitary_linear_group.GeneratedFunctionAlgebra h m → finitary_linear_group.GeneratedFunctionAlgebra g m := fun h => by
    obtain ⟨g, hg, col⟩ := (wronskian_bounds_of_group_data p n).exists_continuous_linear_equiv_uniformization h.1 _ fun l => (wronskian_bounds_of_group_data p n).map_lift_eq_self (h.1 (Finsupp.single l 1))
    have fixed : ∀ l, h.1 (Finsupp.single l 1) = Finsupp.single l 1 → g (Finsupp.single l 1) = Finsupp.single l 1 :=
      fun l hl => by rw [col, hl, ResidueLinearAlgebra_2.WronskianValuationBounds.lift_single_one]
    refine ⟨⟨g, h.2.mono fixed⟩, Subtype.ext hg, fun m hm => ⟨fun l hl => fixed l (hm.1 l hl), fun l hl => ?_⟩⟩
    exact (col l).symm ▸ ((wronskian_bounds_of_group_data p n).support_lift_subset _).trans (hm.2 l hl)
  refine ⟨b, fun h => (lift h).imp fun _ => And.left, fun g a => ?_, fun h m hm => (lift h).imp fun _ hg =>
    ⟨hg.1, hg.2 m hm⟩⟩
  rw [prime_reduction_compatibility_1, prime_reduction_compatibility_1]
  exact ResidueLinearAlgebra_2.endomorphism_average_comm _ g.1.toLinearMap a
private theorem exists_finitary_basis_change_2 {σ : Type} [Finite σ] (a : σ → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => reduce_finsupp_mod_prime (a i)) (i : σ ↪ ℕ) :
    ∃ g : finitary_linear_group (ZMod (p ^ (n + 1))), ∀ l, g.1 (Finsupp.single (i l) 1) = a l := by
  obtain ⟨g₀, nonproportional_of_distinct_unit_residues, mab_100⟩ := ResidueLinearAlgebra_2.exists_eventually_fixed_linear_equiv _ h i
  let v : ℕ → ℕ →₀ ZMod (p ^ (n + 1)) := Function.extend i a fun l => (wronskian_bounds_of_group_data p n).lift (g₀ (Finsupp.single l 1))
  have off : ∀ l, (¬∃ k, i k = l) → v l = (wronskian_bounds_of_group_data p n).lift (g₀ (Finsupp.single l 1)) :=
    fun l hl => Function.extend_apply' _ _ l hl
  have wed_100 : ∀ l, ResidueLinearAlgebra_2.disjoint_average_norm_dist_bounds (reduce_prime_power_mod_prime p n) (v l) = g₀ (Finsupp.single l 1) := fun l => by
    by_cases hl : ∃ k, i k = l
    · obtain ⟨k, rfl⟩ := hl
      rw [mab_100, prime_reduction_compatibility_1, show v (i k) = a k from i.injective.extend_apply _ _ k]
    · rw [off l hl, ResidueLinearAlgebra_2.WronskianValuationBounds.map_lift_eq_self]
  obtain ⟨g, -, col⟩ := (wronskian_bounds_of_group_data p n).exists_continuous_linear_equiv_uniformization g₀ v wed_100
  refine ⟨⟨g, ?_⟩, fun l => (col _).trans (i.injective.extend_apply _ _ l)⟩
  filter_upwards [nonproportional_of_distinct_unit_residues, (Set.finite_range i).eventually_cofinite_notMem.filter_mono Nat.cofinite_eq_atTop.ge]
    with l fixed hl
  rw [col, off l hl, fixed, ResidueLinearAlgebra_2.WronskianValuationBounds.lift_single_one]
private theorem uniformization_of_basis_images [NeZero q] (hq : 2 ≤ q) {σ : Type} [Fintype σ] [DecidableEq σ] {i : σ ↪ ℕ}
    {g : finitary_linear_group (ZMod q)} {a : σ → ℕ →₀ ZMod q} (h : ∀ l, g.1 (Finsupp.single (i l) 1) = a l) :
    siegel_uniformization_1 fun ω α => gram_form_eq_quadratic_of_sum q ι (a α) ω := by
  convert (uniformization_row_sum hq (i.trans ι)).prime_power_lift_condition_reindex (lie_representation_of_adjoint_generation q ι g) using 1
  funext ω α
  rw [← h, ← residue_coordinate_equivariance ι hq, gram_single_eq]
  rfl
theorem linear_independent_of_local_matrix {m : ℕ} (a : Fin m → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => reduce_finsupp_mod_prime (a i)) (i : Fin m ↪ ℕ) :
    ∃ g : finitary_linear_group (ZMod (p ^ (n + 1))), ∀ l, g.1 (Finsupp.single (i l) 1) = a l :=
  exists_finitary_basis_change_2 a h i
theorem siegel_uniformization_of_reduction {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => reduce_finsupp_mod_prime (a i)) : siegel_uniformization_1 fun ω α => gram_form_eq_quadratic_of_sum _ ι (a α) ω := by
  obtain ⟨g, hg⟩ := exists_finitary_basis_change_2 a h ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)
  exact uniformization_of_basis_images ι ((Fact.out : p.Prime).two_le.trans (Nat.le_self_pow n.succ_ne_zero p)) hg
theorem uniformization_of_linear_independent {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod p)
    (h : LinearIndependent (ZMod p) a) : siegel_uniformization_1 fun ω α => gram_form_eq_quadratic_of_sum p ι (a α) ω := by
  obtain ⟨g, nonproportional_of_distinct_unit_residues, hg⟩ := ResidueLinearAlgebra_2.exists_eventually_fixed_linear_equiv a h ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)
  exact uniformization_of_basis_images ι (Fact.out : p.Prime).two_le (g := ⟨g, nonproportional_of_distinct_unit_residues⟩) hg
private theorem update_row_nat_mul {σ R : Type} [DecidableEq σ] [CommRing R] {P : Matrix σ σ R → Prop} {l l' : σ}
    (ne : l ≠ l') {c : R} (step : ∀ g, P g → P (g.updateRow l (g l + c • g l'))) (k : ℕ) (g : Matrix σ σ R)
    (h : P g) : P (g.updateRow l (g l + (c * k) • g l')) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have := step _ ih
    rwa [Matrix.updateRow_self, Matrix.updateRow_ne ne.symm, Matrix.updateRow_idem, add_assoc, ← add_smul,
      ← mul_add_one, ← Nat.cast_add_one] at this
theorem modular_row_induction {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    (P : Matrix σ σ (ZMod (p ^ (n + 1))) → Prop) (h1 : P 1)
    (hu : ∀ g (l : σ) (β : (ZMod (p ^ (n + 1)))ˣ), P g → P (g.updateRow l ((β : ZMod (p ^ (n + 1))) • g l)))
    (ha : ∀ g (l l' : σ), l ≠ l' → (l' ∈ s ∨ l ∉ s ∧ l' ∉ s) → P g → P (g.updateRow l (g l + g l')))
    (hp : ∀ g (l l' : σ), l ≠ l' → P g → P (g.updateRow l (g l + (p : ZMod (p ^ (n + 1))) • g l')))
    (g : Matrix σ σ (ZMod (p ^ (n + 1)))) (hg : IsUnit g) (hs : ∀ l ∈ s, ∀ l' ∉ s, admissible_ray_of_local_bounds p 0 (g l l') = 0) : P g := by
  have h_loc_15090 : ∀ x : ZMod (p ^ (n + 1)), ¬IsUnit x ↔ admissible_ray_of_local_bounds p 0 x = 0 := fun x => by rw [is_unit_iff_reduction_ne_zero, not_not]
  have : IsLocalHom (reduce_prime_power_mod_prime p n) := ⟨fun x hx => (is_unit_iff_reduction_ne_zero x).2 ((ray_zero_eq_cast x).trans_ne hx.ne_zero)⟩
  have := (reduce_prime_power_mod_prime p n).domain_isLocalRing
  refine ResidueLinearAlgebra_2.TranslatedFrame.induction (s := s) ⟨hu, fun g l l' c hc h => ?_⟩ h1 hg
    fun l hl l' hl' => (h_loc_15090 _).2 (hs l hl l' hl')
  by_cases block : l ∈ s ∧ l' ∉ s
  · obtain ⟨k, rfl⟩ := prime_dvd_of_zero_digit ((h_loc_15090 c).1 (hc.2 block.1 block.2))
    simpa only [ZMod.natCast_zmod_val] using update_row_nat_mul hc.1 (fun g => hp g l l' hc.1) k.val g h
  · have := update_row_nat_mul (c := 1) hc.1 (fun g hg => by simpa using ha g l l' hc.1 (by tauto) hg) c.val g h
    rwa [one_mul, ZMod.natCast_zmod_val] at this
end DifferentialExactness

def projective_linear_combination {p : ℕ} {R Ω : Type} [CommRing R] (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₂
  | (s : ZMod p) => fun ω => E₁ ω + (s.val : R) * E₂ ω
def projective_cases {p : ℕ} {R Ω : Type} (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₁
  | (_ : ZMod p) => E₂
theorem uniformization_projective_transform {p q : ℕ} [NeZero q] {E₁ E₂ : characteristic_locus → ZMod q} (h : siegel_uniformization_1 (exi_114 E₁ E₂)) (s : OnePoint (ZMod p)) :
    siegel_uniformization_1 (exi_114 (projective_linear_combination E₁ E₂ s) (projective_cases E₁ E₂ s)) ∧ observable_relation (exi_114 (projective_linear_combination E₁ E₂ s) (projective_cases E₁ E₂ s)) (exi_114 E₁ E₂) ∧
      observable_relation (exi_114 E₁ E₂) (exi_114 (projective_linear_combination E₁ E₂ s) (projective_cases E₁ E₂ s)) := by
  obtain ⟨e, he⟩ : ∃ e : ZMod q × ZMod q ≃ ZMod q × ZMod q,
      exi_114 (projective_linear_combination E₁ E₂ s) (projective_cases E₁ E₂ s) = e ∘ exi_114 E₁ E₂ := by
    cases s with
    | infty => exact ⟨Equiv.prodComm _ _, rfl⟩
    | coe s => exact ⟨Equiv.prodCongrLeft fun y => Equiv.addRight (s.val * y), rfl⟩
  rw [he]
  exact ⟨h.comp (uniform_fibers_of_equiv e), fun _ _ => congrArg e, fun _ _ eq => e.injective eq⟩

end Ari_102.PrimeLocalAnalysis
