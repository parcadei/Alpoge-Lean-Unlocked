module
public import P.ExistsFactorialCoordinates_M62282

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialRelations_11

open MvPolynomial w_arith.number_field_valuation_condition_1 w_arith.AbelianHeights_1

variable {R K ι : Type} [CommRing R] [Field K] [Algebra R K]

def indexed_coordinate_family_condition (R : Type) [CommRing R] [Algebra R K] [Fintype ι] (y : ι → K) (m : ℕ) (v : (Fin m → ι) → K) : Prop :=
  ∀ b : (Fin m → ι) → R, ∑ γ, algebraMap R K (b γ) * relation_term_combination y γ = 0 → ∑ γ, algebraMap R K (b γ) * v γ = 0

abbrev indexed_local_error (B : Type) [CommRing B] [Algebra B K] (y : ι → K) {m : ℕ} (γ : Fin m → ι) : local_sq_error_cutoff_estimate B y m :=
  ⟨relation_term_combination y γ, monomial_mem_span_1 B y γ⟩

theorem cutoff_le_span_relation_terms (B : Type) [CommRing B] [Algebra B K] (y : ι → K) (m : ℕ) :
    local_sq_error_cutoff_estimate B y m ≤ Submodule.span B (Set.range (relation_term_combination (m := m) y)) := by
  induction m with
  | zero =>
    rw [local_sq_error_cutoff_estimate, pow_zero, Submodule.one_eq_span]
    refine Submodule.span_mono ?_
    rintro _ rfl
    exact ⟨Fin.elim0, by simp [relation_term_combination]⟩
  | succ m ih =>
    rw [local_sq_error_cutoff_estimate, pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨β, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨Fin.snoc β a, by simp [relation_term_combination, Fin.prod_univ_castSucc]⟩

theorem exists_monomial_expansion_1 (B : Type) [CommRing B] [Algebra B K] [Fintype ι] (y : ι → K) (m : ℕ)
    [Module.Projective B (local_sq_error_cutoff_estimate B y m)] :
    ∃ s : local_sq_error_cutoff_estimate B y m →ₗ[B] ((Fin m → ι) → B), ∀ u, ∑ γ, s u γ • indexed_local_error B y γ = u := by
  let f := Fintype.linearCombination B (fun γ : Fin m → ι => indexed_local_error B y γ)
  have hf : Function.Surjective f := by
    rintro ⟨u, hu⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun B).1 (cutoff_le_span_relation_terms B y m hu)
    refine ⟨c, Subtype.ext ?_⟩
    simpa [f, Fintype.linearCombination_apply] using hc
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  exact ⟨s, fun u => by simpa [f, Fintype.linearCombination_apply] using LinearMap.congr_fun hs u⟩

omit [Algebra R K] in
theorem exists_power_clearing_denominators [Algebra R K] {α : Type} [Fintype α]
    (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0) (f : α → localization_relation_of_weighted_sum_eq_zero K h) :
    ∃ (e : ℕ) (r : α → R), ∀ a, algebraMap R K (r a) = algebraMap R K h ^ e * f a := by
  have := localization_away_of_kernel hinj hh
  obtain ⟨⟨_, e, rfl⟩, he⟩ := IsLocalization.exist_integer_multiples (Submonoid.powers h) Finset.univ f
  choose r hr using fun a => he a (Finset.mem_univ a)
  exact ⟨e, r, fun a => by simpa [Algebra.smul_def] using congrArg Subtype.val (hr a)⟩

theorem indexed_coordinate_family_condition.localization_relation_of_weighted_sum_eq_zero [Fintype ι] (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0) {y : ι → K}
    {m : ℕ} {v : (Fin m → ι) → K} (wed_100 : indexed_coordinate_family_condition R y m v) (b : (Fin m → ι) → localization_relation_of_weighted_sum_eq_zero K h)
    (hb : ∑ γ, (b γ : K) * relation_term_combination y γ = 0) : ∑ γ, (b γ : K) * v γ = 0 := by
  obtain ⟨e, r, hr⟩ := exists_power_clearing_denominators hinj hh b
  have hK : algebraMap R K h ^ e ≠ 0 := pow_ne_zero _ fun e => hh (hinj (by rw [e, map_zero]))
  have h1 := wed_100 r (by simp_rw [hr, mul_assoc, ← Finset.mul_sum, hb, mul_zero])
  simp_rw [hr, mul_assoc, ← Finset.mul_sum] at h1
  exact (mul_eq_zero.1 h1).resolve_left hK

def coordinate_contraction {B : Type} [CommRing B] [Algebra R B] [Algebra B K] [Fintype ι] {y : ι → K} {m : ℕ}
    (s : local_sq_error_cutoff_estimate B y m →ₗ[B] ((Fin m → ι) → B)) (v : (Fin m → ι) → R) : local_sq_error_cutoff_estimate B y m →ₗ[B] B :=
  ∑ δ, algebraMap R B (v δ) • (LinearMap.proj δ ∘ₗ s)

omit [Algebra R K] in
theorem coefficient_pairing_eq_sum {B : Type} [CommRing B] [Algebra R B] [Algebra B K] [Fintype ι] {y : ι → K}
    {m : ℕ} (s : local_sq_error_cutoff_estimate B y m →ₗ[B] ((Fin m → ι) → B)) (v : (Fin m → ι) → R) (u : local_sq_error_cutoff_estimate B y m) :
    coordinate_contraction s v u = ∑ δ, algebraMap R B (v δ) * s u δ := by
  simp [coordinate_contraction, LinearMap.sum_apply, Algebra.smul_def]

theorem localized_monomial_formula [Fintype ι] (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0)
    {y : ι → K} {m : ℕ} {s : local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K h) y m →ₗ[localization_relation_of_weighted_sum_eq_zero K h] ((Fin m → ι) → localization_relation_of_weighted_sum_eq_zero K h)}
    (hs : ∀ u, ∑ γ, s u γ • indexed_local_error (localization_relation_of_weighted_sum_eq_zero K h) y γ = u) {v : (Fin m → ι) → R}
    (wed_100 : indexed_coordinate_family_condition R y m fun γ => algebraMap R K (v γ)) (γ : Fin m → ι) :
    coordinate_contraction s v (indexed_local_error (localization_relation_of_weighted_sum_eq_zero K h) y γ) = algebraMap R _ (v γ) := by
  classical
  set x := s (indexed_local_error (localization_relation_of_weighted_sum_eq_zero K h) y γ) with hx
  have h1 : ∑ δ, (x δ : K) * relation_term_combination y δ = relation_term_combination y γ := by
    have := congrArg Subtype.val (hs (indexed_local_error (localization_relation_of_weighted_sum_eq_zero K h) y γ))
    simpa [Algebra.smul_def] using this
  have h2 := wed_100.localization_relation_of_weighted_sum_eq_zero hinj hh (x - Pi.single γ 1) (by
    simp [sub_mul, Finset.sum_sub_distrib, h1, Pi.single_apply, apply_ite (fun z : localization_relation_of_weighted_sum_eq_zero K h => (z : K))])
  apply Subtype.ext
  rw [coefficient_pairing_eq_sum]
  have h3 : ∀ δ, (((x - Pi.single γ (1 : localization_relation_of_weighted_sum_eq_zero K h)) : (Fin m → ι) → localization_relation_of_weighted_sum_eq_zero K h) δ : K) =
      x δ - if δ = γ then 1 else 0 := by
    intro δ
    by_cases e : δ = γ <;> simp [e]
  simp only [h3, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, sub_eq_zero] at h2
  simpa [mul_comm] using h2

theorem linear_map_ext_monomials {B : Type} [CommRing B] [Algebra B K] [Fintype ι] {y : ι → K} {m : ℕ}
    {s : local_sq_error_cutoff_estimate B y m →ₗ[B] ((Fin m → ι) → B)} (hs : ∀ u, ∑ γ, s u γ • indexed_local_error B y γ = u)
    {φ ψ : local_sq_error_cutoff_estimate B y m →ₗ[B] B} (h : ∀ γ, φ (indexed_local_error B y γ) = ψ (indexed_local_error B y γ)) : φ = ψ := by
  ext u
  rw [← hs u, map_sum, map_sum]
  simp_rw [map_smul, h]

theorem relations_generated_after_base_change [Fintype ι] (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0)
    {y : ι → K} {m n : ℕ} (F : Fin n → (Fin m → ι) → R)
    (hF : ∀ j, indexed_coordinate_family_condition R y m fun γ => algebraMap R K (F j γ))
    (hgen : ∀ a : (Fin m → ι) → localization_relation_of_weighted_sum_eq_zero K h,
      (∀ b : (Fin m → ι) → localization_relation_of_weighted_sum_eq_zero K h, ∑ γ, (b γ : K) * relation_term_combination y γ = 0 → ∑ γ, (b γ : K) * a γ = 0) →
        ∃ z : Fin n → localization_relation_of_weighted_sum_eq_zero K h, ∀ γ, (a γ : K) = ∑ j, (z j : K) * algebraMap R K (F j γ))
    [Module.Projective (localization_relation_of_weighted_sum_eq_zero K h) (local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K h) y m)] :
    ∃ l : Fin n → local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K h) y m →ₗ[localization_relation_of_weighted_sum_eq_zero K h] localization_relation_of_weighted_sum_eq_zero K h,
      (∀ j γ, l j (indexed_local_error (localization_relation_of_weighted_sum_eq_zero K h) y γ) = algebraMap R (localization_relation_of_weighted_sum_eq_zero K h) (F j γ)) ∧
      ∃ t : Fin n → local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K h) y m, ∀ u, u = ∑ j, l j u • t j := by
  obtain ⟨s, hs⟩ := exists_monomial_expansion_1 (localization_relation_of_weighted_sum_eq_zero K h) y m
  have hl : ∀ j γ, coordinate_contraction s (F j) (indexed_local_error (localization_relation_of_weighted_sum_eq_zero K h) y γ) = algebraMap R (localization_relation_of_weighted_sum_eq_zero K h) (F j γ) :=
    fun j γ => localized_monomial_formula hinj hh hs (hF j) γ
  refine ⟨fun j => coordinate_contraction s (F j), hl, ?_⟩
  have h_loc_18213 : ∀ γ, ∃ z : Fin n → localization_relation_of_weighted_sum_eq_zero K h, ∀ δ,
      (s (indexed_local_error (localization_relation_of_weighted_sum_eq_zero K h) y δ) γ : K) = ∑ j, (z j : K) * algebraMap R K (F j δ) := by
    intro γ
    refine hgen (fun δ => s (indexed_local_error (localization_relation_of_weighted_sum_eq_zero K h) y δ) γ) fun b hb => ?_
    have h0 : ∑ δ, b δ • indexed_local_error (localization_relation_of_weighted_sum_eq_zero K h) y δ = 0 :=
      Subtype.ext (by simpa [Algebra.smul_def] using hb)
    have h1 : ∑ δ, b δ * s (indexed_local_error (localization_relation_of_weighted_sum_eq_zero K h) y δ) γ = 0 := by
      have := congrArg (fun u => s u γ) h0
      simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_zero,
        Pi.zero_apply] using this
    exact_mod_cast congrArg Subtype.val h1
  choose z hz using h_loc_18213
  refine ⟨fun j => ∑ γ, z γ j • indexed_local_error (localization_relation_of_weighted_sum_eq_zero K h) y γ, fun u => ?_⟩
  have key : ∀ γ, s u γ = ∑ j, z γ j * coordinate_contraction s (F j) u := by
    intro γ
    have e := linear_map_ext_monomials hs (φ := LinearMap.proj γ ∘ₗ s)
      (ψ := ∑ j, z γ j • coordinate_contraction s (F j)) fun δ => by
        rw [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.sum_apply]
        simp_rw [LinearMap.smul_apply, hl, smul_eq_mul]
        apply Subtype.ext
        rw [hz γ δ]
        push_cast
        rfl
    simpa using LinearMap.congr_fun e u
  conv_lhs => rw [← hs u]
  simp_rw [key, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun γ _ => by rw [mul_comm]

end w_arith.AbelianHeights_1.PolynomialRelations_11
