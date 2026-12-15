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

private def reduce_prime_power_mod_prime (p n : ℕ) : ZMod (p ^ (n + 1)) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p)

private theorem ray_zero_eq_cast {n : ℕ} (x : ZMod (p ^ (n + 1))) : admissible_ray_of_local_bounds p 0 x = reduce_prime_power_mod_prime p n x := by
  rw [admissible_ray_of_local_bounds, reduce_prime_power_mod_prime, ZMod.castHom_apply, ZMod.cast_eq_val, pow_zero, Nat.div_one]

theorem prime_power_reduction_eq_cast_hom {j n : ℕ} (h : j ≤ n) (x : ZMod (p ^ n)) :
    dist_le_of_rare_residue_error p j x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j)) x := by
  rw [dist_le_of_rare_residue_error, ZMod.natCast_val, ZMod.castHom_apply]

theorem residue_reduction_add {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) :
    dist_le_of_rare_residue_error p j (x + y) = dist_le_of_rare_residue_error p j x + dist_le_of_rare_residue_error p j y := by simp only [prime_power_reduction_eq_cast_hom h, map_add]

theorem reduce_prime_pow_mul {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) :
    dist_le_of_rare_residue_error p j (x * y) = dist_le_of_rare_residue_error p j x * dist_le_of_rare_residue_error p j y := by simp only [prime_power_reduction_eq_cast_hom h, map_mul]

theorem residue_comp_self {n : ℕ} (x : ZMod (p ^ n)) : dist_le_of_rare_residue_error p n x = x := ZMod.natCast_zmod_val x

set_option linter.unusedVariables false in
theorem residue_residue {i j n : ℕ} (h : i ≤ j) (h' : j ≤ n) (x : ZMod (p ^ n)) :
    dist_le_of_rare_residue_error p i (dist_le_of_rare_residue_error p j x) = dist_le_of_rare_residue_error p i x := by
  simp only [prime_power_reduction_eq_cast_hom, h, h', h.trans h', ← RingHom.comp_apply, ZMod.castHom_comp]

theorem witt_reduction_eq_iff {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) :
    dist_le_of_rare_residue_error p j x = dist_le_of_rare_residue_error p j y ↔ (p : ZMod (p ^ n)) ^ j ∣ x - y := by
  rw [prime_power_reduction_eq_cast_hom h, prime_power_reduction_eq_cast_hom h, ← sub_eq_zero, ← map_sub]
  refine ⟨fun hz => ?_, fun ⟨c, hc⟩ => by
    rw [hc, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]⟩
  rw [← ZMod.natCast_zmod_val (x - y), map_natCast, ZMod.natCast_eq_zero_iff] at hz
  exact hz.elim fun k hk => ⟨k, by rw [← ZMod.natCast_zmod_val (x - y), hk]; push_cast; rfl⟩

theorem is_unit_residue_reduction {j n : ℕ} (h : j ≤ n) {x : ZMod (p ^ n)} (hx : IsUnit x) :
    IsUnit (dist_le_of_rare_residue_error p j x) := by rw [prime_power_reduction_eq_cast_hom h]; exact hx.map _

theorem is_unit_iff_reduction_ne_zero {n : ℕ} (x : ZMod (p ^ (n + 1))) : IsUnit x ↔ admissible_ray_of_local_bounds p 0 x ≠ 0 := by
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff n.succ_pos,
    Nat.coprime_comm, (Fact.out : p.Prime).coprime_iff_not_dvd, admissible_ray_of_local_bounds, ZMod.natCast_zmod_val x,
    pow_zero, Nat.div_one, Ne, ZMod.natCast_eq_zero_iff]

set_option linter.unusedVariables false in
theorem ray_truncate_of_lt {i j n : ℕ} (h : i < j) (h' : j ≤ n) (x : ZMod (p ^ n)) :
    admissible_ray_of_local_bounds p i (dist_le_of_rare_residue_error p j x) = admissible_ray_of_local_bounds p i x := by
  simp only [admissible_ray_of_local_bounds, dist_le_of_rare_residue_error, ZMod.val_natCast]
  rw [show p ^ j = p ^ i * p ^ (j - i) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self, ZMod.natCast_eq_natCast_iff',
    Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]

theorem residue_digit_reduce_prime_power (i j : ℕ) (x : ZMod (p ^ (j + 1))) : admissible_ray_of_local_bounds p i (reduce_prime_power p j x) = admissible_ray_of_local_bounds p (i + 1) x := by
  rw [admissible_ray_of_local_bounds, admissible_ray_of_local_bounds, reduce_prime_power, ZMod.val_natCast, Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul
    (Nat.Prime.pos Fact.out)).2 (pow_succ p j ▸ ZMod.val_lt x)), Nat.div_div_eq_div_mul,
    ← pow_succ']

theorem residue_digit_zero_add {n : ℕ} (x y : ZMod (p ^ (n + 1))) :
    admissible_ray_of_local_bounds p 0 (x + y) = admissible_ray_of_local_bounds p 0 x + admissible_ray_of_local_bounds p 0 y := by simp [admissible_ray_of_local_bounds]

theorem residue_zero_mul {n : ℕ} (x y : ZMod (p ^ (n + 1))) :
    admissible_ray_of_local_bounds p 0 (x * y) = admissible_ray_of_local_bounds p 0 x * admissible_ray_of_local_bounds p 0 y := by simp [admissible_ray_of_local_bounds]

private theorem padic_coefficient_precomp_equiv {Γ Γ' Δ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Δ]
    (e : Γ ≃ Γ') {f : Γ' → Δ} (hf : padic_coefficient_condition f) : padic_coefficient_condition (f ∘ e) := fun c => by
  rw [Fintype.card_congr e, ← hf c]
  congr 1
  exact Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl)

theorem residue_map_of_le {j n : ℕ} (h : j ≤ n) : padic_coefficient_condition (dist_le_of_rare_residue_error p j : ZMod (p ^ n) → _) := by
  rw [show (dist_le_of_rare_residue_error p j : ZMod (p ^ n) → _) =
    ⇑(ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j))).toAddMonoidHom from funext (prime_power_reduction_eq_cast_hom h)]
  exact prime_condition_of_surjective _ (ZMod.ringHom_surjective _)

theorem residue_digits_bijective (n : ℕ) :
    Function.Bijective fun (x : ZMod (p ^ n)) (i : Fin n) => admissible_ray_of_local_bounds p i x := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y hxy => ?_, by simp [ZMod.card]⟩
  have key (k : ℕ) (hk : k ≤ n) : x.val % p ^ k = y.val % p ^ k := by
    induction k with | zero => simp [Nat.mod_one] | succ k ih =>
      rw [Nat.mod_pow_succ, Nat.mod_pow_succ, ih (by omega), congrArg (p ^ k * ·) ?_]
      simpa [admissible_ray_of_local_bounds, ZMod.natCast_eq_natCast_iff'] using congrFun hxy ⟨k, hk⟩
  exact ZMod.val_injective _ (by simpa [Nat.mod_eq_of_lt (ZMod.val_lt _)] using key n le_rfl)

theorem admissible_ray_prime_power {i n : ℕ} (h : i < n) : padic_coefficient_condition (admissible_ray_of_local_bounds p i : ZMod (p ^ n) → _) :=
  padic_coefficient_precomp_equiv (Equiv.ofBijective _ (residue_digits_bijective (p := p) n))
    (prime_condition_of_surjective (Pi.evalAddMonoidHom (fun _ : Fin n => ZMod p) ⟨i, h⟩) fun c => ⟨fun _ => c, rfl⟩)

theorem padic_condition_reduce_prime_power (j : ℕ) : padic_coefficient_condition (reduce_prime_power p j) := by
  have hb : Function.Bijective fun x : ZMod (p ^ (j + 1)) => (admissible_ray_of_local_bounds p 0 x, reduce_prime_power p j x) := by
    refine (Fintype.bijective_iff_injective_and_card _).2
      ⟨fun x y hxy => ?_, by simp [ZMod.card, pow_succ']⟩
    obtain ⟨h0, h1⟩ := Prod.mk.inj hxy
    refine (residue_digits_bijective (j + 1)).1 (funext fun i => Fin.cases h0 (fun i => ?_) i)
    simpa only [Fin.val_succ, ← residue_digit_reduce_prime_power] using congrArg (admissible_ray_of_local_bounds p i) h1
  exact padic_coefficient_precomp_equiv (Equiv.ofBijective _ hb)
    (prime_condition_of_surjective (AddMonoidHom.snd _ _) Prod.snd_surjective)

section

private theorem prime_ne_zero_1 : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

attribute [local instance] prime_ne_zero_1

private theorem digit_nat_cast {n i : ℕ} (hi : i < n + 1) (N : ℕ) :
    admissible_ray_of_local_bounds p i (N : ZMod (p ^ (n + 1))) = ((N / p ^ i : ℕ) : ZMod p) := by
  have hsplit : p ^ (n + 1) = p ^ i * p ^ (n + 1 - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi.le]
  rw [admissible_ray_of_local_bounds, ZMod.val_natCast, hsplit, Nat.mod_mul_right_div_self, ZMod.natCast_eq_natCast_iff']
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))

private theorem reduce_prime_power_add_mul (j r h : ℕ) :
    reduce_prime_power p j ((r + p * h : ℕ) : ZMod (p ^ (j + 1))) = ((r / p : ℕ) : ZMod (p ^ j)) + h := by
  rw [reduce_prime_power, ZMod.val_natCast, pow_succ', Nat.mod_mul_right_div_self, ZMod.natCast_mod,
    Nat.add_mul_div_left _ _ (Fact.out : p.Prime).pos, Nat.cast_add]

end

theorem bijective_residue_digit_split (j : ℕ) :
    Function.Bijective fun x : ZMod (p ^ (j + 1)) => (admissible_ray_of_local_bounds p 0 x, reduce_prime_power p j x) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2
    ⟨fun norm_bound_operator_action ↦ ⟨((norm_bound_operator_action.1.val + p * norm_bound_operator_action.2.val : ℕ) : ZMod (p ^ (j + 1))), ?_⟩, by simp [pow_succ']⟩
  dsimp only
  rw [reduce_prime_power_add_mul, digit_nat_cast (Nat.succ_pos j), Nat.div_eq_of_lt (ZMod.val_lt norm_bound_operator_action.1)]
  simp

theorem residue_add_carry (j : ℕ) : ∃ κ : ZMod p → ZMod p → ZMod (p ^ j), ∀ x y : ZMod (p ^ (j + 1)),
    reduce_prime_power p j (x + y) = reduce_prime_power p j x + reduce_prime_power p j y + κ (admissible_ray_of_local_bounds p 0 x) (admissible_ray_of_local_bounds p 0 y) := by
  refine ⟨fun a b ↦ ((a.val + b.val) / p : ℕ), fun x y ↦ ?_⟩
  have hsum : x + y = ((x.val % p + y.val % p + p * (x.val / p + y.val / p) : ℕ) :
      ZMod (p ^ (j + 1))) := by
    rw [show x.val % p + y.val % p + p * (x.val / p + y.val / p) = x.val + y.val by
      have := Nat.mod_add_div x.val p; have := Nat.mod_add_div y.val p; rw [mul_add]; omega]
    simp
  rw [hsum, reduce_prime_power_add_mul]
  simp only [admissible_ray_of_local_bounds, reduce_prime_power, ZMod.val_natCast, pow_zero, Nat.div_one]
  push_cast
  ring

theorem reduce_prime_power_mul (j : ℕ) (β : ZMod (p ^ (j + 1))) : ∃ κ : ZMod p → ZMod (p ^ j), ∀ x,
    reduce_prime_power p j (β * x) = dist_le_of_rare_residue_error p j β * reduce_prime_power p j x + κ (admissible_ray_of_local_bounds p 0 x) := by
  refine ⟨fun a ↦ (β.val * a.val / p : ℕ), fun x ↦ ?_⟩
  have height_bound_prod : β * x = ((β.val * (x.val % p) + p * (β.val * (x.val / p)) : ℕ) :
      ZMod (p ^ (j + 1))) := by
    rw [mul_left_comm, ← mul_add, Nat.mod_add_div]
    simp
  rw [height_bound_prod, reduce_prime_power_add_mul]
  simp only [admissible_ray_of_local_bounds, reduce_prime_power, dist_le_of_rare_residue_error, ZMod.val_natCast, pow_zero, Nat.div_one]
  push_cast
  ring

theorem base_residue_add_up (j : ℕ) (x : ZMod (p ^ (j + 1))) (y : ZMod (p ^ j)) :
    reduce_prime_power p j (x + up p j y) = reduce_prime_power p j x + y ∧ admissible_ray_of_local_bounds p 0 (x + up p j y) = admissible_ray_of_local_bounds p 0 x := by
  have hx : x + up p j y = ((x.val + p * y.val : ℕ) : ZMod (p ^ (j + 1))) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val]; rfl
  rw [hx, reduce_prime_power_add_mul, digit_nat_cast (Nat.succ_pos j)]
  simp [reduce_prime_power, admissible_ray_of_local_bounds]

theorem up_reduce_eq_prime_mul (j : ℕ) (x : ZMod (p ^ (j + 1))) : up p j (dist_le_of_rare_residue_error p j x) = p * x := by
  rw [up, dist_le_of_rare_residue_error, ZMod.val_natCast, ← Nat.mul_mod_mul_left, ← pow_succ', ZMod.natCast_mod,
    Nat.cast_mul, ZMod.natCast_zmod_val]

theorem digit_sum_product {σ : Type} [Fintype σ] {n i : ℕ} (hi : i < n + 1) (a : σ → ZMod (p ^ (n + 1))) :
    ∃ κ : (σ → ZMod (p ^ i)) → ZMod p, ∀ x : σ → ZMod (p ^ (n + 1)),
      admissible_ray_of_local_bounds p i (∑ α, a α * x α) = ∑ α, admissible_ray_of_local_bounds p 0 (a α) * admissible_ray_of_local_bounds p i (x α) + κ fun α => dist_le_of_rare_residue_error p i (x α) := by
  refine ⟨fun z ↦ ((∑ α, (a α).val * (z α).val) / p ^ i : ℕ), fun x ↦ ?_⟩
  have hsum : ∑ α, a α * x α = ((∑ α, (a α).val * ((x α).val % p ^ i) +
      p ^ i * ∑ α, (a α).val * ((x α).val / p ^ i) : ℕ) : ZMod (p ^ (n + 1))) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, mul_left_comm (p ^ i), ← mul_add,
      Nat.mod_add_div]
    simp
  rw [hsum, digit_nat_cast hi, Nat.add_mul_div_left _ _ (pow_pos (Fact.out : p.Prime).pos i)]
  simp only [dist_le_of_rare_residue_error, admissible_ray_of_local_bounds, ZMod.val_natCast, pow_zero, Nat.div_one]
  push_cast
  ring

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
  let top : ℕ → ℕ := fun l => (g.1 (Finsupp.single l 1)).support.sup id + 1
  refine eventually_atTop.2 ⟨max N ((Finset.range N).sup top), fun n hn => ⟨fun l hl =>
    hN l ((le_max_left _ _).trans (hn.trans hl)), fun l hl k hk => Finset.mem_range.2 ?_⟩⟩
  rcases lt_or_ge l N with h_ne_zero_180 | h_ne_zero_180
  · exact ((Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)).trans_le (Finset.le_sup (f := top)
      (Finset.mem_range.2 h_ne_zero_180))).trans_le ((le_max_right _ _).trans hn)
  · rw [hN l h_ne_zero_180] at hk
    exact (Finset.mem_singleton.1 (Finsupp.support_single_subset hk)).trans_lt hl

variable (q : ℕ) (ι : ℕ ↪ ℕ)

def gram_form_eq_quadratic_of_sum (a : ℕ →₀ ZMod q) : characteristic_locus → ZMod q := fun ω => a.sum fun l c => c * exists_geometric_bound_of_generators q (ι l) ω

def prime_measure_indices (n : ℕ) : Finset prime_measure_index := (Finset.range n).image fun l => sum_sq_norm_inner_matrix_mul_vec_eq q (ι l)

private theorem gram_form_eq_evaluation (a : ℕ →₀ ZMod q) (ω : characteristic_locus) : gram_form_eq_quadratic_of_sum q ι a ω = ResidueLinearAlgebra_2.ev q ι ω a := by
  simp [gram_form_eq_quadratic_of_sum, ResidueLinearAlgebra_2.ev, Finsupp.linearCombination_apply, smul_eq_mul]

private theorem arithmetic_action_renames_indices (hq : 2 ≤ q) {g : finitary_linear_group (ZMod q)} {n : ℕ} (h : finitary_linear_group.GeneratedFunctionAlgebra g n) :
    Renaming (ResidueLinearAlgebra_2.arithmeticAction_1 ι hq g.1) (prime_measure_indices q ι n) :=
  ResidueLinearAlgebra_2.permutation_fixed_coordinates ι hq (ResidueLinearAlgebra_2.eval_arithmetic_action_1 ι hq g.1)
    (fun ω _ hn => ResidueLinearAlgebra_2.inverse_action_fixed_off_range ι hq g.1 ω hn)
    (fun l hl => h.1 l (by simpa using hl)) (fun l hl => h.2 l (by simpa using hl))

theorem exists_ideal_character_1 : ∃ ρ : finitary_linear_group (ZMod q) →* residue_coordinate_space, 2 ≤ q → ∀ g,
    (∀ a, prime_power_lift_condition_reindex (ρ g) (gram_form_eq_quadratic_of_sum q ι a) = gram_form_eq_quadratic_of_sum q ι (g.1 a)) ∧
    ∀ n, finitary_linear_group.GeneratedFunctionAlgebra g n → Renaming (ρ g).1 (prime_measure_indices q ι n) := by
  by_cases hq : 2 ≤ q
  · refine ⟨⟨⟨fun g => ⟨ResidueLinearAlgebra_2.arithmeticAction_1 ι hq g.1, (finitary_linear_group.eventually_finitary_condition g).exists.elim fun _ hn =>
      ⟨_, arithmetic_action_renames_indices q ι hq hn⟩⟩, Subtype.ext (map_one _)⟩,
      fun _ _ => Subtype.ext (map_mul _ _ _)⟩,
      fun _ g => ⟨fun a => funext fun ω => ?_, fun _ hn => arithmetic_action_renames_indices q ι hq hn⟩⟩
    change gram_form_eq_quadratic_of_sum q ι a ((ResidueLinearAlgebra_2.arithmeticAction_1 ι hq g.1).symm ω) = _
    rw [gram_form_eq_evaluation, gram_form_eq_evaluation]
    exact ResidueLinearAlgebra_2.eval_arithmetic_action_1 ι hq g.1 ω a
  · exact ⟨1, fun h => absurd h hq⟩

def lie_representation_of_adjoint_generation : finitary_linear_group (ZMod q) →* residue_coordinate_space := (exists_ideal_character_1 q ι).choose

variable {q}

theorem residue_coordinate_equivariance (hq : 2 ≤ q) (g : finitary_linear_group (ZMod q)) (a) :
    prime_power_lift_condition_reindex (lie_representation_of_adjoint_generation q ι g) (gram_form_eq_quadratic_of_sum q ι a) = gram_form_eq_quadratic_of_sum q ι (g.1 a) :=
  (Classical.choose_spec (exists_ideal_character_1 q ι) hq g).1 a

theorem renaming_of_generated_algebra (hq : 2 ≤ q) {g : finitary_linear_group (ZMod q)} {n} (h : finitary_linear_group.GeneratedFunctionAlgebra g n) :
    Renaming (lie_representation_of_adjoint_generation q ι g).1 (prime_measure_indices q ι n) :=
  (Classical.choose_spec (exists_ideal_character_1 q ι) hq g).2 n h

theorem gram_single_eq (l : ℕ) : gram_form_eq_quadratic_of_sum q ι (Finsupp.single l 1) = exists_geometric_bound_of_generators q (ι l) :=
  funext fun _ => by simp [gram_form_eq_quadratic_of_sum]

theorem form_add_period (a b) : gram_form_eq_quadratic_of_sum q ι (a + b) = fun ω => gram_form_eq_quadratic_of_sum q ι a ω + gram_form_eq_quadratic_of_sum q ι b ω :=
  funext fun _ => Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

theorem gram_form_smul (c : ZMod q) (a) : gram_form_eq_quadratic_of_sum q ι (c • a) = fun ω => c * gram_form_eq_quadratic_of_sum q ι a ω :=
  funext fun _ => by simp [gram_form_eq_quadratic_of_sum, Finsupp.sum_smul_index', Finsupp.mul_sum, mul_assoc]

theorem depends_on_of_support_subset_range {a : ℕ →₀ ZMod q} {n : ℕ} (h : a.support ⊆ Finset.range n) :
    DependsOn (gram_form_eq_quadratic_of_sum q ι a) (prime_measure_indices q ι n : Set prime_measure_index) := fun ω ω' hω =>
  Finset.sum_congr rfl fun l hl => by simp only [exists_geometric_bound_of_generators, hω _ (Finset.mem_image_of_mem _ (h hl))]

theorem weighted_indices_spec (hq : 2 ≤ q) (n : ℕ) :
    (FilteredNilpotentGenerators.extract_weighted_indices (prime_measure_indices q ι n)).Is fun ω (l : Fin n) => exists_geometric_bound_of_generators q (ι l) ω := by
  refine Setoid.ext fun ω ω' => ?_
  rw [Setoid.ker_def, FilteredNilpotentGenerators.exists_complex_lattice_realization, RelationTerm.move, Setoid.comap_rel, Ari_102.exists_integral_tuple_of_valuation_bound, Setoid.ker_def]
  simp only [FilteredNilpotentGenerators.extract_weighted_indices, OneMemClass.coe_one, funext_iff, Subtype.forall]
  refine ⟨fun h m hm => ?_, fun h l =>
    (ResidueLinearAlgebra_2.coordinate_eq_iff hq).2 (h _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 l.isLt)))⟩
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hm
  exact (ResidueLinearAlgebra_2.coordinate_eq_iff hq).1 (h ⟨l, Finset.mem_range.1 hl⟩)

theorem lie_representation_support_bound (hq : 2 ≤ q) {g : finitary_linear_group (ZMod q)} {s : Finset ℕ}
    (h : ∀ l ∉ s, g.1 (Finsupp.single l 1) = Finsupp.single l 1) :
    Renaming (lie_representation_of_adjoint_generation q ι g).1 (s.image (fun l => sum_sq_norm_inner_matrix_mul_vec_eq q (ι l)) ∪
      (s.biUnion fun l => (g.1 (Finsupp.single l 1)).support).image fun l => sum_sq_norm_inner_matrix_mul_vec_eq q (ι l)) := by
  have exi_115 : ∀ ω a, ResidueLinearAlgebra_2.ev q ι ((lie_representation_of_adjoint_generation q ι g).val.symm ω) a =
      ResidueLinearAlgebra_2.ev q ι ω (g.val a) := fun ω a => by
    simpa [ResidueLinearAlgebra_2.ev, gram_form_eq_quadratic_of_sum, Finsupp.linearCombination_apply, smul_eq_mul] using
      congrFun (residue_coordinate_equivariance ι hq g a) ω
  have h_mem_588 : ∀ ω (n : prime_measure_index), (∀ l, sum_sq_norm_inner_matrix_mul_vec_eq q (ι l) ≠ n) → (lie_representation_of_adjoint_generation q ι g).val.symm ω n = ω n := by
    intro ω n hn
    obtain ⟨N, hN⟩ := (finitary_linear_group.eventually_finitary_condition g).exists
    simpa using (congrFun (Setoid.ker_def.1 ((renaming_of_generated_algebra ι hq hN).1 ((lie_representation_of_adjoint_generation q ι g).val.symm ω)))
      ⟨n, fun h => by obtain ⟨l, -, hl⟩ := Finset.mem_image.1 h; exact hn l hl⟩).symm
  rw [← Finset.image_union]
  refine ResidueLinearAlgebra_2.permutation_fixed_coordinates ι hq exi_115 h_mem_588
    (fun l hl => h l fun h' => hl (Finset.mem_union_left _ h')) fun l hl => ?_
  by_cases hls : l ∈ s
  · exact (Finset.subset_biUnion_of_mem (fun l => (g.val (Finsupp.single l 1)).support) hls).trans
      Finset.subset_union_right
  · rw [h l hls]; exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hl)

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def reduce_finsupp_mod_prime (a : ℕ →₀ ZMod (p ^ (n + 1))) : ℕ →₀ ZMod p := a.mapRange (admissible_ray_of_local_bounds p 0) (by simp [admissible_ray_of_local_bounds])

private theorem prime_dvd_of_zero_digit {x : ZMod (p ^ (n + 1))} (h : admissible_ray_of_local_bounds p 0 x = 0) :
    (p : ZMod (p ^ (n + 1))) ∣ x := by
  simp only [admissible_ray_of_local_bounds, pow_zero, Nat.div_one, ZMod.natCast_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  exact ⟨k, by rw [← ZMod.natCast_zmod_val x, hk, Nat.cast_mul]⟩

private def wronskian_bounds_of_group_data (p n : ℕ) [Fact p.Prime] : ResidueLinearAlgebra_2.WronskianValuationBounds (reduce_prime_power_mod_prime p n) where
  sec c := c.val
  independence_identity := by simp
  const_mul_map_mem_section := by rw [ZMod.val_one, Nat.cast_one]
  map_section c := by rw [map_natCast, ZMod.natCast_zmod_val]
  π := p
  nil := ⟨n + 1, by rw [← Nat.cast_pow, ZMod.natCast_self]⟩
  dvd x h := prime_dvd_of_zero_digit ((ray_zero_eq_cast x).trans h)

private theorem reduce_finsupp_eq_map (a : ℕ →₀ ZMod (p ^ (n + 1))) : reduce_finsupp_mod_prime a = ResidueLinearAlgebra_2.disjoint_average_norm_dist_bounds (reduce_prime_power_mod_prime p n) a :=
  Finsupp.ext fun k => by
    simp only [reduce_finsupp_mod_prime, ResidueLinearAlgebra_2.disjoint_average_norm_dist_bounds, Finsupp.mapRange_apply]; exact ray_zero_eq_cast _

theorem exists_surjective_reduction_mod_prime : ∃ b : finitary_linear_group (ZMod (p ^ (n + 1))) →* finitary_linear_group (ZMod p), Function.Surjective b ∧
    (∀ g a, (b g).1 (reduce_finsupp_mod_prime a) = reduce_finsupp_mod_prime (g.1 a)) ∧ ∀ h m, finitary_linear_group.GeneratedFunctionAlgebra h m → ∃ g, b g = h ∧ finitary_linear_group.GeneratedFunctionAlgebra g m := by
  have hb (g : (ℕ →₀ ZMod (p ^ (n + 1))) ≃ₗ[ZMod (p ^ (n + 1))] (ℕ →₀ ZMod (p ^ (n + 1)))) a :
      ResidueLinearAlgebra_2.extend_finsupp_equiv (reduce_prime_power_mod_prime p n) g (ResidueLinearAlgebra_2.disjoint_average_norm_dist_bounds (reduce_prime_power_mod_prime p n) a) =
        ResidueLinearAlgebra_2.disjoint_average_norm_dist_bounds (reduce_prime_power_mod_prime p n) (g a) := ResidueLinearAlgebra_2.endomorphism_average_comm _ _ a
  have ring_hom_ext_of_surjective_mod {e e' : (ℕ →₀ ZMod p) ≃ₗ[ZMod p] (ℕ →₀ ZMod p)}
      (h : ∀ a, e (ResidueLinearAlgebra_2.disjoint_average_norm_dist_bounds (reduce_prime_power_mod_prime p n) a) = e' (ResidueLinearAlgebra_2.disjoint_average_norm_dist_bounds (reduce_prime_power_mod_prime p n) a)) : e = e' :=
    LinearEquiv.ext fun z => by rw [← (wronskian_bounds_of_group_data p n).map_lift_eq_self z]; exact h _
  let b : finitary_linear_group (ZMod (p ^ (n + 1))) →* finitary_linear_group (ZMod p) :=
    { toFun := fun g => ⟨ResidueLinearAlgebra_2.extend_finsupp_equiv (reduce_prime_power_mod_prime p n) g.1, g.2.mono fun k hk => by
        have := hb g.1 (Finsupp.single k 1)
        rwa [hk, ResidueLinearAlgebra_2.map_finsupp_single, map_one] at this⟩
      map_one' := Subtype.ext (ring_hom_ext_of_surjective_mod fun a => hb _ a)
      map_mul' := fun g g' => Subtype.ext (ring_hom_ext_of_surjective_mod fun a => by
        show ResidueLinearAlgebra_2.extend_finsupp_equiv _ (g.1 * g'.1) _ = ResidueLinearAlgebra_2.extend_finsupp_equiv _ g.1 (ResidueLinearAlgebra_2.extend_finsupp_equiv _ g'.1 _)
        rw [hb, hb, hb]; rfl) }
  have lift : ∀ h m, finitary_linear_group.GeneratedFunctionAlgebra h m → ∃ g, b g = h ∧ finitary_linear_group.GeneratedFunctionAlgebra g m := by
    intro h m hm
    obtain ⟨g, hg, wed_100⟩ := (wronskian_bounds_of_group_data p n).exists_continuous_linear_equiv_uniformization h.1 (fun k => if k < m then
      (wronskian_bounds_of_group_data p n).lift (h.1 (Finsupp.single k 1)) else Finsupp.single k 1) fun k => by
        split_ifs with hk
        · exact (wronskian_bounds_of_group_data p n).map_lift_eq_self _
        · rw [ResidueLinearAlgebra_2.map_finsupp_single, map_one, hm.1 k (not_lt.1 hk)]
    have fix : ∀ k, m ≤ k → g (Finsupp.single k 1) = Finsupp.single k 1 := fun k hk => by
      simp [wed_100, not_lt.2 hk]
    exact ⟨⟨g, eventually_atTop.2 ⟨m, fix⟩⟩, Subtype.ext hg, fix, fun l hl => by
      rw [wed_100]; simp only [hl, ↓reduceIte]; exact ((wronskian_bounds_of_group_data p n).support_lift_subset _).trans (hm.2 l hl)⟩
  refine ⟨b, fun h => ?_, fun g a => by rw [reduce_finsupp_eq_map, reduce_finsupp_eq_map]; exact hb g.1 a, lift⟩
  obtain ⟨m, hm⟩ := (finitary_linear_group.eventually_finitary_condition h).exists
  exact (lift h m hm).imp fun _ => And.left

theorem linear_independent_of_local_matrix {m : ℕ} (a : Fin m → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => reduce_finsupp_mod_prime (a i)) (i : Fin m ↪ ℕ) :
    ∃ g : finitary_linear_group (ZMod (p ^ (n + 1))), ∀ l, g.1 (Finsupp.single (i l) 1) = a l := by
  obtain ⟨h', exi_115, hh⟩ := ResidueLinearAlgebra_2.exists_eventually_fixed_linear_equiv (fun l => reduce_finsupp_mod_prime (a l)) h i
  let v : ℕ → ℕ →₀ ZMod (p ^ (n + 1)) :=
    Function.extend i a fun k => (wronskian_bounds_of_group_data p n).lift (h' (Finsupp.single k 1))
  have wed_100 : ∀ k, ResidueLinearAlgebra_2.disjoint_average_norm_dist_bounds (reduce_prime_power_mod_prime p n) (v k) = h' (Finsupp.single k 1) := fun k => by
    by_cases hk : ∃ l, i l = k
    · obtain ⟨l, rfl⟩ := hk
      rw [show v (i l) = a l from i.injective.extend_apply _ _ _, ← reduce_finsupp_eq_map, hh]
    · rw [show v k = _ from Function.extend_apply' _ _ _ hk, ResidueLinearAlgebra_2.WronskianValuationBounds.map_lift_eq_self]
  obtain ⟨g, -, hg⟩ := ResidueLinearAlgebra_2.WronskianValuationBounds.exists_continuous_linear_equiv_uniformization (wronskian_bounds_of_group_data p n) h' v wed_100
  have h_le_8549 : ∀ᶠ k in atTop, ∀ l, i l ≠ k := eventually_atTop.2
    ⟨Finset.univ.sup (fun l => i l) + 1, fun k hk l hl => by
      have := Finset.le_sup (f := fun l => i l) (Finset.mem_univ l)
      omega⟩
  refine ⟨⟨g, (exi_115.and h_le_8549).mono fun k hk => ?_⟩, fun l => ?_⟩
  · rw [hg, show v k = _ from Function.extend_apply' _ _ _ (by rintro ⟨l, hl⟩; exact hk.2 l hl),
      hk.1, ResidueLinearAlgebra_2.WronskianValuationBounds.lift_single_one]
  · exact (hg _).trans (i.injective.extend_apply _ _ _)

private theorem exists_finitary_basis_change_1 (ι : ℕ ↪ ℕ) {q : ℕ} [NeZero q] (hq : 2 ≤ q) {σ : Type}
    [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod q)
    (ha : ∀ i : Fin (Fintype.card σ) ↪ ℕ, ∃ g : finitary_linear_group (ZMod q),
      ∀ l, g.1 (Finsupp.single (i l) 1) = a ((Fintype.equivFin σ).symm l)) :
    siegel_uniformization_1 fun ω α => gram_form_eq_quadratic_of_sum q ι (a α) ω := by
  obtain ⟨g, hg⟩ := ha Fin.valEmbedding
  convert siegel_uniformization_1.prime_power_lift_condition_reindex (uniformization_row_sum (σ := σ) hq
    (((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding).trans ι)) (lie_representation_of_adjoint_generation q ι g) using 1
  funext ω α
  rw [← Equiv.symm_apply_apply (Fintype.equivFin σ) α, ← hg, ← residue_coordinate_equivariance ι hq, gram_single_eq]
  simp

theorem siegel_uniformization_of_reduction {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => reduce_finsupp_mod_prime (a i)) : siegel_uniformization_1 fun ω α => gram_form_eq_quadratic_of_sum _ ι (a α) ω :=
  exists_finitary_basis_change_1 ι ((Fact.out : p.Prime).two_le.trans (Nat.le_self_pow n.succ_ne_zero p)) a
    (linear_independent_of_local_matrix _ (h.comp _ (Fintype.equivFin σ).symm.injective))

theorem uniformization_of_linear_independent {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod p)
    (h : LinearIndependent (ZMod p) a) : siegel_uniformization_1 fun ω α => gram_form_eq_quadratic_of_sum p ι (a α) ω := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine exists_finitary_basis_change_1 ι (Fact.out : p.Prime).two_le a fun i => ?_
  obtain ⟨g, exi_115, hh⟩ := ResidueLinearAlgebra_2.exists_eventually_fixed_linear_equiv (a ∘ (Fintype.equivFin σ).symm)
    (h.comp _ (Fintype.equivFin σ).symm.injective) i
  exact ⟨⟨g, exi_115⟩, hh⟩

theorem modular_row_induction {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    (P : Matrix σ σ (ZMod (p ^ (n + 1))) → Prop) (h1 : P 1)
    (hu : ∀ g (l : σ) (β : (ZMod (p ^ (n + 1)))ˣ), P g →
      P (g.updateRow l ((β : ZMod (p ^ (n + 1))) • g l)))
    (ha : ∀ g (l l' : σ), l ≠ l' → (l' ∈ s ∨ l ∉ s ∧ l' ∉ s) → P g →
      P (g.updateRow l (g l + g l')))
    (hp : ∀ g (l l' : σ), l ≠ l' → P g →
      P (g.updateRow l (g l + (p : ZMod (p ^ (n + 1))) • g l')))
    (g : Matrix σ σ (ZMod (p ^ (n + 1)))) (hg : IsUnit g)
    (hs : ∀ l ∈ s, ∀ l' ∉ s, admissible_ray_of_local_bounds p 0 (g l l') = 0) : P g := by
  have h_loc_6260 (x : ZMod (p ^ (n + 1))) : ¬IsUnit x ↔ admissible_ray_of_local_bounds p 0 x = 0 := by rw [is_unit_iff_reduction_ne_zero, not_not]
  have : Nontrivial (ZMod (p ^ (n + 1))) :=
    ZMod.nontrivial_iff.2 (Nat.one_lt_pow n.succ_ne_zero (Fact.out : p.Prime).one_lt).ne'
  have : IsLocalRing (ZMod (p ^ (n + 1))) := IsLocalRing.of_nonunits_add fun a b ha hb => by
    simp only [mem_nonunits_iff, h_loc_6260] at ha hb ⊢
    rw [residue_digit_zero_add, ha, hb, add_zero]
  refine ResidueLinearAlgebra_2.TranslatedFrame.induction (s := s) ⟨hu, fun g l l' c hc hg' => ?_⟩ h1 hg
    fun l hl l' hl' => (h_loc_6260 _).2 (hs l hl l' hl')
  have iter : ∀ w : ZMod (p ^ (n + 1)), (∀ g, P g → P (g.updateRow l (g l + w • g l'))) →
      ∀ (k : ℕ) g, P g → P (g.updateRow l (g l + ((k : ZMod (p ^ (n + 1))) * w) • g l')) := by
    intro w hw k
    induction k with
    | zero => intro g hg; simpa using hg
    | succ k ih =>
      intro g hg
      convert hw _ (ih g hg) using 1
      ext i j
      by_cases hi : i = l
      · subst hi; simp [Matrix.updateRow_apply, Ne.symm hc.1]; ring
      · simp [Matrix.updateRow_apply, hi]
  by_cases exists_bounded_automorphy_factor_1 : l ∈ s ∧ l' ∉ s
  · obtain ⟨k', hk'⟩ := prime_dvd_of_zero_digit ((h_loc_6260 c).1 (hc.2 exists_bounded_automorphy_factor_1.1 exists_bounded_automorphy_factor_1.2))
    have := iter p (fun g hg => hp g l l' hc.1 hg) k'.val g hg'
    rwa [ZMod.natCast_zmod_val, mul_comm k' (p : ZMod (p ^ (n + 1))), ← hk'] at this
  · have := iter 1 (fun g hg => by simpa using ha g l l' hc.1 (by tauto) hg) c.val g hg'
    rwa [mul_one, ZMod.natCast_zmod_val] at this

end DifferentialExactness

def projective_linear_combination {p : ℕ} {R Ω : Type} [CommRing R] (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₂
  | (s : ZMod p) => fun ω => E₁ ω + (s.val : R) * E₂ ω

def projective_cases {p : ℕ} {R Ω : Type} (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₁
  | (_ : ZMod p) => E₂

private def integral_shear_equiv {p : ℕ} {R : Type} [CommRing R] : OnePoint (ZMod p) → R × R ≃ R × R
  | OnePoint.infty => Equiv.prodComm R R
  | (s : ZMod p) => ⟨fun v => (v.1 + s.val * v.2, v.2), fun v => (v.1 - s.val * v.2, v.2),
      fun _ => by simp, fun _ => by simp⟩

theorem uniformization_projective_transform {p q : ℕ} [NeZero q] {E₁ E₂ : characteristic_locus → ZMod q} (h : siegel_uniformization_1 (exi_114 E₁ E₂))
    (s : OnePoint (ZMod p)) :
    siegel_uniformization_1 (exi_114 (projective_linear_combination E₁ E₂ s) (projective_cases E₁ E₂ s)) ∧
      observable_relation (exi_114 (projective_linear_combination E₁ E₂ s) (projective_cases E₁ E₂ s)) (exi_114 E₁ E₂) ∧
      observable_relation (exi_114 E₁ E₂) (exi_114 (projective_linear_combination E₁ E₂ s) (projective_cases E₁ E₂ s)) := by
  rw [show exi_114 (projective_linear_combination E₁ E₂ s) (projective_cases E₁ E₂ s) = fun ω => integral_shear_equiv s (exi_114 E₁ E₂ ω) by
    induction s using OnePoint.rec <;> rfl]
  exact ⟨FiniteMeasureModels.siegel_uniformization_comp_equiv h _, fun _ _ => congrArg _,
    fun _ _ hω => (integral_shear_equiv s).injective hω⟩

end Ari_102.PrimeLocalAnalysis
