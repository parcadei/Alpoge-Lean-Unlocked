import P.ThetaValueTable_M75688
import P.ComputableTowerConstant_M48566
import P.PowMulMemOfSpanMulLe_M88735

namespace NumberFieldEmbeddings_1

open Eff_100 NumberField IntermediateField int_106.Int_102

variable {L : Equ_100} [NumberField L] {p n : ℕ}

private theorem exists_basis_sub_norm_ge_one [Fact p.Prime] (h : ¬ (p : ℤ) ∣ discr L) (ι : Alg_100 →+* PadicAlgCl p) {γ : RingAut Alg_100}
    {z : Alg_100} (hz : z ∈ L) (ne : γ z ≠ z) :
    ∃ i, 1 ≤ ‖ι (γ (RingOfIntegers.basis L i : L) - (RingOfIntegers.basis L i : L))‖ := by
  obtain ⟨y, hy⟩ := exists_integral_separator_of_ne (padic_condition_of_not_dvd_discriminant h) (ι.comp ((γ : Alg_100 →+* Alg_100).comp (algebraMap L Alg_100)))
    (ι.comp (algebraMap L Alg_100)) fun e => ne (ι.injective (RingHom.congr_fun e ⟨z, hz⟩))
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => ‖ι (γ (RingOfIntegers.basis L i : L) - (RingOfIntegers.basis L i : L))‖)
    (have := (RingOfIntegers.basis L).index_nonempty; Finset.univ_nonempty)
  let j := algebraMap (𝓞 L) Alg_100
  exact ⟨i, (hy.trans_eq (one_mul _)).trans (norm_le_of_basis_bound_1 ((ι.comp ((γ : Alg_100 →+* Alg_100).comp j)).toAddMonoidHom -
    (ι.comp j).toAddMonoidHom) (norm_nonneg _) (fun k => (congrArg norm (map_sub ι _ _)).ge.trans
      (hi k (Finset.mem_univ k))) y)⟩

theorem number_field_prime_condition_holds_1 : intermediate_number_field_condition_1 := fun L _ n => by
  refine ⟨fun h p hp hn c => ?_, fun h z hz p hp ι γ hn f => by_contra fun ne => ?_⟩
  · have := Fact.mk hp
    have : NumberField (⊥ : Equ_100) := {}
    refine IdealMatrices.not_dvd_discr_of_trivial_inertia (K := ⊥) (fun c => ?_) (fun w hw γ ⟨E, f⟩ z hz => h z hz E.p E.e γ.1
      (hn.trans_eq ((Nat.prime_dvd_prime_iff_eq E.prime.out hp).1 (Int.natCast_dvd_natCast.1
        ((PairedCoreHypotheses.TaggedMatrixPreservation.sub_is_relative_derivation_iff ⟨E.p, E.e, E.above⟩ _).1 hw))).symm) f) (Int.natCast_dvd.1 c)
    rw [discr_eq_discr_of_algEquiv _ (botEquiv ℚ Alg_100), discr_rat] at c
    exact hp.not_dvd_one c
  obtain ⟨i, hi⟩ := exists_basis_sub_norm_ge_one (h p hp.out hn) ι hz ne
  exact hi.not_gt (by simpa using f _ (abs_le_one_of_is_integral (ι.comp (algebraMap L Alg_100)) _))

private theorem local_implicit_function_estimate [hp : Fact p.Prime] (h : (p : ℤ) ∣ discr L) : ∃ (x y : 𝓞 L) (k : ℕ)
    (ι : L →+* PadicAlgCl p), y * p = x ^ (k + 1) ∧ ‖(p : PadicAlgCl p)‖ < ‖ι x‖ := by
  by_contra! c
  have hu : int_106.padic_abelian_variety_condition L p := fun ι z hz => by
    have le : (Ideal.span {(p : 𝓞 L)}).radical ≤ (pol_102 ι).asIdeal := (pol_102 ι).isPrime.isRadical.radical_le_iff.2
      ((Ideal.span_singleton_le_iff_mem _).2 ((nat_cast_mem_prime_ideal_iff ι).2 dvd_rfl))
    obtain ⟨x, ⟨k, hk⟩, hx⟩ := SetLike.not_le_iff_exists.1 fun s : (Ideal.span {(p : 𝓞 L)}).radical ≤
        (pol_102 ι).asIdeal ^ 2 => by
      obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.2 s
      have I₀ : I ≠ 0 := by
        rintro rfl
        simpa [hp.out.ne_zero] using Ideal.le_radical.trans hI.le
      have : (pol_102 ι).asIdeal * I ≤ (pol_102 ι).asIdeal ^ 2 * I := hI ▸ fun a ha => Ideal.mem_radical_of_pow_mem
        (hI ▸ Ideal.mul_mono_right (Ideal.pow_le_self two_ne_zero) (mul_pow _ I 2 ▸ Ideal.pow_mem_pow ha 2))
      rw [← Ideal.dvd_iff_le, mul_dvd_mul_iff_right I₀, sq] at this
      exact (pol_102 ι).irreducible.not_isUnit ((pol_102 ι).irreducible.squarefree _ this)
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (Ideal.pow_mem_of_pow_mem _ hk k.le_succ)
    have eventually_norm_sub_fderiv_le_second_variable := valuation_of_mem_not_mem_sq (le ⟨k, hk⟩) hx
    have lt : ‖ι x‖ < 1 := le ⟨k, hk⟩
    have pos : 0 < ‖ι x‖ := norm_pos_iff.2 fun e => hx (by
      rw [map_eq_zero, RingOfIntegers.coe_eq_zero_iff] at e
      exact e ▸ zero_mem _)
    have e := norm_eq_uniformizer_zpow ι eventually_norm_sub_fderiv_le_second_variable (Nat.cast_ne_zero.2 hp.out.ne_zero : (p : L) ≠ 0)
    rw [map_natCast] at e
    have up : ‖(p : PadicAlgCl p)‖ ≤ ‖ι x‖ := e.trans_le ((zpow_le_zpow_right_of_le_one₀ pos lt.le
      ((zpow_lt_one_iff_right_of_lt_one₀ pos lt).1 (e ▸ norm_nat_cast_lt_one_iff_dvd.2 dvd_rfl))).trans_eq (zpow_one _))
    exact ⟨_, by rw [norm_eq_uniformizer_zpow ι eventually_norm_sub_fderiv_le_second_variable hz, le_antisymm (c x y k ι hy) up, padic_norm_prime, inv_zpow']⟩
  have h2 := padic_discriminant_lower_bound le_rfl (exists_integral_separator_of_ne hu)
  rw [one_pow, one_mul, ← norm_natAbs] at h2
  exact absurd (norm_nat_cast_lt_one_iff_dvd.2 (Int.natCast_dvd.1 h)) (not_lt.2 h2)

private theorem place_action_iff_discr {z : Alg_100} [NumberField ℚ⟮z⟯] :
    place_action_condition n z ↔ ∀ p : ℕ, p.Prime → n < p → ¬ (p : ℤ) ∣ discr ℚ⟮z⟯ :=
  Iff.trans ⟨fun h x hx p hp ι γ hn f => ind_102.val_166.mem_generator_stabilizer_iff.2 (@h p hp ι γ hn f) x hx,
    fun h => h z (mem_adjoin_simple_self ℚ z)⟩ (number_field_prime_condition_holds_1 _ n)

private theorem number_field_weierstrass_extension (z : Alg_100) : NumberField ℚ⟮z⟯ :=
  have := adjoin.finiteDimensional ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z).isIntegral
  {}

private theorem fixed_or_generated_by_differences {z : Alg_100} : place_action_condition n z ↔ ∃ l : List Alg_100,
    (∀ x ∈ l, valuation_compatible_subalgebra n x {w | w ∈ [1]}) ∧
      ∀ γ : RingAut Alg_100, γ z = z ∨ valuation_compatible_subalgebra n 1 {w | w ∈ l.map fun x => γ x - x} := by
  have := number_field_weierstrass_extension z
  refine ⟨fun h => ⟨Finset.univ.toList.map fun i => (RingOfIntegers.basis ℚ⟮z⟯ i : ℚ⟮z⟯), fun x hx p _ ι _ => ?_,
    fun γ => or_iff_not_imp_left.2 fun ne p hp ι hn => ?_⟩, fun ⟨l, int, h⟩ p _ ι γ hn f =>
      (h γ).resolve_right fun d => ?_⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact ⟨1, by simp, one_ne_zero, by simpa using abs_le_one_of_is_integral (ι.comp (algebraMap ℚ⟮z⟯ Alg_100)) _⟩
  · obtain ⟨i, hi⟩ := exists_basis_sub_norm_ge_one (place_action_iff_discr.1 h p hp.out hn) ι (mem_adjoin_simple_self ℚ z) ne
    exact ⟨_, List.mem_map_of_mem (List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ i))),
      fun e => hi.not_gt (by simp [e]), by rwa [map_one, norm_one]⟩
  obtain ⟨_, m, -, le⟩ := d p ι hn
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 m
  exact le.not_gt (by simpa using f x (by simpa using int x hx p ι hn))

private theorem exists_incompatible_pair {z : Alg_100} : ¬ place_action_condition n z ↔ ∃ w : Alg_100 × ℕ × ℕ, w.2.1.Prime ∧
    w.1 ∈ ℚ⟮z⟯ ∧ valuation_compatible_subalgebra n (w.1 ^ (w.2.2 + 1)) {v | v ∈ [(w.2.1 : Alg_100)]} ∧
      ¬ valuation_compatible_subalgebra n w.1 {v | v ∈ [(w.2.1 : Alg_100)]} := by
  have := number_field_weierstrass_extension z
  rw [place_action_iff_discr]
  refine ⟨fun h => ?_, fun ⟨⟨x, p, k⟩, hp, hx, d, d'⟩ h => d' fun q hq ι hn =>
    ⟨p, by simp, Nat.cast_ne_zero.2 hp.ne_zero, ?_⟩⟩
  · push Not at h
    obtain ⟨p, hp, hn, h⟩ := h
    have := Fact.mk hp
    obtain ⟨x, y, k, ι, e, lt⟩ := local_implicit_function_estimate h
    refine ⟨⟨(x : ℚ⟮z⟯), p, k⟩, hp, Subtype.prop _, fun q _ τ _ =>
      ⟨p, by simp, Nat.cast_ne_zero.2 hp.ne_zero, ?_⟩, fun d => ?_⟩
    · have := congrArg (algebraMap _ Alg_100) e
      rw [map_mul, map_pow, map_natCast] at this
      refine (congrArg (‖τ ·‖) this).ge.trans ?_
      rw [map_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_le_one_of_is_integral (τ.comp (algebraMap ℚ⟮z⟯ Alg_100)) y)
    let _ := ι.toAlgebra
    have : Algebra.IsAlgebraic ℚ⟮z⟯ Alg_100 := Algebra.IsAlgebraic.tower_top (K := ℚ) _
    let τ : Alg_100 →ₐ[ℚ⟮z⟯] PadicAlgCl p := IsAlgClosed.lift
    obtain ⟨_, m, -, le⟩ := d p τ.toRingHom hn
    rw [List.mem_singleton.1 m, map_natCast] at le
    exact lt.not_ge ((congrArg norm (τ.commutes _)).ge.trans le)
  obtain ⟨_, m, -, le⟩ := d q ι hn
  rw [List.mem_singleton.1 m, map_pow, norm_pow, map_natCast] at le
  rw [map_natCast]
  by_cases c : q ∣ p
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq.out hp).1 c
    rcases eq_or_ne x 0 with rfl | x₀
    · simp
    obtain ⟨a, ha⟩ := padic_condition_of_not_dvd_discriminant (h q hp hn) (ι.comp (algebraMap ℚ⟮z⟯ Alg_100)) ⟨x, hx⟩ (mt Subtype.ext_iff.1 x₀)
    have lt := (pow_lt_one_iff_of_nonneg (norm_nonneg _) k.succ_ne_zero).1 (le.trans_lt (norm_nat_cast_lt_one_iff_dvd.2 c))
    rw [show ‖ι x‖ = _ from ha] at lt ⊢
    rw [padic_norm_prime, ← zpow_neg_one]
    exact zpow_le_zpow_right₀ one_lt_exponent_1.le (Int.le_sub_one_of_lt ((zpow_lt_one_iff_right₀ one_lt_exponent_1).1 lt))
  exact ((pow_le_one_iff_of_nonneg (norm_nonneg _) k.succ_ne_zero).1
    (le.trans (IsUltrametricDist.norm_natCast_le_one _ _))).trans (not_lt.1 (mt norm_nat_cast_lt_one_iff_dvd.1 c))

open ind_102.val_166

attribute [local irreducible] Computable ComputablePred REPred valuation_compatible_subalgebra place_action_condition bounded_height_family_estimate

variable [Primcodable Alg_100]
  (exists_center_of_affine_open : ComputablePred fun x : ℕ × Alg_100 × List Alg_100 => valuation_compatible_subalgebra x.1 x.2.1 {z | z ∈ x.2.2})
include exists_center_of_affine_open

private theorem computable_valuation_compatible_subalgebra {α : Type} [Primcodable α] {f : α → ℕ} {u : α → Alg_100} {l : α → List Alg_100}
    (hf : Computable f) (hu : Computable u) (hl : Computable l) :
    ComputablePred fun a => valuation_compatible_subalgebra (f a) (u a) {z | z ∈ l a} :=
  (comp_pow_eq_pow_comp exists_center_of_affine_open (hf.pair (hu.pair hl))).of_eq fun _ => Iff.rfl

section
variable [ComputableAlgebraicArithmetic]

private theorem bounded_height_list_step {I : List Alg_100 × List Alg_100 → List (List Alg_100)} (hI : Computable I) :
    ComputablePred fun a : (ℕ × Alg_100) × List Alg_100 => (∀ x ∈ a.2, valuation_compatible_subalgebra a.1.1 x {w | w ∈ [1]}) ∧
    ∀ t ∈ I ([], a.1.2 :: a.2), bounded_height_family_estimate (a.1.2 :: a.2) t a.1.2 = a.1.2 ∨
      valuation_compatible_subalgebra a.1.1 1 {w | w ∈ a.2.map fun x => bounded_height_family_estimate (a.1.2 :: a.2) t x - x} := by
  refine eventually_mono ?_ ?_
  · refine computable_pred_forall_mem_list ?_ (by fun_prop)
    exact computable_valuation_compatible_subalgebra exists_center_of_affine_open (by fun_prop) .snd (.const _)
  refine computable_pred_forall_mem_list ?_ (by fun_prop)
  exact computable_pred_or (computable_pred_eq (by fun_prop) (by fun_prop)) (computable_valuation_compatible_subalgebra exists_center_of_affine_open (by fun_prop) (.const _) (by fun_prop))

private theorem exists_incompatible_coordinates : ComputablePred fun b : (ℕ × Alg_100) × Alg_100 × ℕ × ℕ => b.2.2.1.Prime ∧ b.2.1 ∈ ℚ⟮b.1.2⟯ ∧
    valuation_compatible_subalgebra b.1.1 (b.2.1 ^ (b.2.2.2 + 1)) {v | v ∈ [(b.2.2.1 : Alg_100)]} ∧
      ¬ valuation_compatible_subalgebra b.1.1 b.2.1 {v | v ∈ [(b.2.2.1 : Alg_100)]} := by
  have h₁ : Computable fun b : (ℕ × Alg_100) × Alg_100 × ℕ × ℕ => b.1.1 := by fun_prop
  have h₂ : Computable fun b : (ℕ × Alg_100) × Alg_100 × ℕ × ℕ => b.2.1 := by fun_prop
  have h₃ : Computable fun b : (ℕ × Alg_100) × Alg_100 × ℕ × ℕ => b.2.2.1 := by fun_prop
  have h₄ : Computable fun b : (ℕ × Alg_100) × Alg_100 × ℕ × ℕ => [(b.2.2.1 : Alg_100)] := by fun_prop
  have h₅ : Computable fun b : (ℕ × Alg_100) × Alg_100 × ℕ × ℕ => b.2.2.2 + 1 := by fun_prop
  have h₆ := comp_pow_eq_pow_comp (ind_102.PolynomialExtensions.computable_generated_membership ind_102.computable_ring_of_algebraic_arithmetic) ((Computable.snd.comp (Computable.fst)).pair h₂)
  exact eventually_mono (computable_pred_prime_comp h₃) (eventually_mono h₆ (eventually_mono 
    (computable_valuation_compatible_subalgebra exists_center_of_affine_open h₁ (computable_pow_of_computable_exponent h₂ h₅) h₄) 
    (computable_valuation_compatible_subalgebra exists_center_of_affine_open h₁ h₂ h₄).not))

end

theorem place_relation_criterion (field : algebraic_numbers_coding_condition) :
    ComputablePred fun x : ℕ × Alg_100 => place_action_condition x.1 x.2 := by
  have : ComputableAlgebraicArithmetic := ⟨field.1, field.2⟩
  obtain ⟨I, hI, image⟩ := ind_102.PolynomialExtensions.exists_automorphism_fixing_set ind_102.computable_ring_of_algebraic_arithmetic
  have yes := ind_102.FieldCoordinates.re_pred_exists_of_computable (bounded_height_list_step exists_center_of_affine_open hI)
  have no := ind_102.FieldCoordinates.re_pred_exists_of_computable (exists_incompatible_coordinates exists_center_of_affine_open)
  simp only [← exists_incompatible_pair] at no
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨yes.of_eq fun a => ?_, no⟩
  rw [fixed_or_generated_by_differences]
  dsimp only
  refine exists_congr fun l => and_congr_right' ?_
  have key (γ : RingAut Alg_100) : bounded_height_family_estimate (a.2 :: l) ((a.2 :: l).map γ) a.2 = γ a.2 ∧
      (l.map fun x => bounded_height_family_estimate (a.2 :: l) ((a.2 :: l).map γ) x - x) = l.map fun x => γ x - x :=
    ⟨mapped_list_estimate_eq_image γ List.mem_cons_self, List.map_congr_left fun x hx => by rw [mapped_list_estimate_eq_image γ (List.mem_cons_of_mem _ hx)]⟩
  refine ⟨fun h γ => ?_, fun h t ht => ?_⟩
  · rw [← (key γ).1, ← (key γ).2]
    exact h _ ((image _ _ _).2 ⟨γ, nofun, rfl⟩)
  obtain ⟨γ, -, rfl⟩ := (image _ _ _).1 ht
  rw [(key γ).1, (key γ).2]
  exact h γ

end NumberFieldEmbeddings_1
