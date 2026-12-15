import P.ExistsUniformValuationBoundOfIsAlgebra_M79169

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.SelfAdjointLieProjection
open Filter PowerSeries Matrix Nat
variable {R A n : Type} [CommRing R] [CommRing A] [Fintype n] [DecidableEq n] {m p : ℕ}
attribute [local instance 10000] Ring.toIntAlgebra AddCommGroup.toIntModule

abbrev map_bilinear_expression (j : Fin m) : Fin m → ℕ := Pi.single j 1
abbrev finite_type_countable_fibre_relations {B : Type} [CommRing B] (c : Matrix n n ℤ) : Matrix n n B := c.map Int.cast
theorem exists_common_coordinate_indexing (I : Fin m → ℕ) : I = 0 ∨ (∃ j, I = Pi.single j 1) ∨ ∃ i j K, I = K + map_bilinear_expression i + map_bilinear_expression j := by
  have k : ∀ I : Fin m → ℕ, I = 0 ∨ ∃ j K, I = K + Pi.single j 1 := fun I => (em _).imp_right fun h =>
    (Function.ne_iff.1 h).imp fun j l => ⟨I - Pi.single j 1, funext fun i => by
      have : I j ≠ 0 := l
      by_cases r : i = j <;> simp [r]; omega⟩
  refine (k I).imp_right fun ⟨j, K, e⟩ => (k K).imp (fun z => ⟨j, by rw [e, z, zero_add]⟩) fun ⟨i, L, z⟩ => ⟨i, j, L, z ▸ e⟩
namespace InseparableResidueComparison
variable (F : InseparableResidueComparison A) (u : Fin m → A) (a : (Fin m → ℕ) → A)
theorem monomial_eval_add (I K : Fin m → ℕ) : local_congruence_of_intertwining u (I + K) = local_congruence_of_intertwining u I * local_congruence_of_intertwining u K := by simp [local_congruence_of_intertwining, pow_add, Finset.prod_mul_distrib]
theorem linear_extension_single (j : Fin m) : local_congruence_of_intertwining u (Pi.single j 1) = u j :=
  (Finset.prod_eq_single j (fun i _ e => by simp [e]) (by simp)).trans (by simp)
theorem frame_coordinate_eval_eq_one (j : Fin m) : F.co (Pi.single j 1) = F.π := by
  simpa [Pi.single_apply, apply_ite factorial] using F.co_mul_vec_eq_map_of_real_mul_vec (Pi.single j 1)
theorem uniformizer_dvd_sum_sub_constant : F.π ∣ F.S u a - a 0 := F.lie_representation_of_adjoint_generation.elim fun _ r => ⟨_, sub_eq_of_eq_add' (F.series_eq_constant_add_uniformizer_mul r.1 u a r.2)⟩
theorem first {𝔟 : Ideal A} {k : ℕ} (l : F.J k ≤ 𝔟) (h : ∀ i j K r, F.co (K + map_bilinear_expression i + map_bilinear_expression j) = F.π * r →
    r * (u i * u j) ∈ 𝔟) : ∃ e ∈ 𝔟, F.S u a = a 0 + F.π * (∑ j, u j * a (Pi.single j 1) + e) := by
  obtain ⟨ρ, r1, r2⟩ := F.lie_representation_of_adjoint_generation (m := m)
  have n : ∀ (K : Fin m → ℕ) j, K + Pi.single j 1 ≠ 0 := fun K j e => by simpa using congrFun e j
  refine ⟨_, (F.evaluation_twist_identity r1 u a).pow_mul_mem_of_span_mul_le l (s := Finset.univ.image fun j => Pi.single j 1) fun I t => ?_, ?_⟩
  · rcases exists_common_coordinate_indexing I with rfl | ⟨j, rfl⟩ | ⟨i, j, K, rfl⟩
    · rw [F.reg _ ((r2 0).symm.trans (if_pos rfl)), zero_mul]; exact zero_mem _
    · exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ j)) t
    · convert 𝔟.mul_mem_right (local_congruence_of_intertwining u K * a (K + map_bilinear_expression i + map_bilinear_expression j)) (h i j K _ ((if_neg (n _ j)).symm.trans (r2 _))) using 1
      rw [monomial_eval_add, monomial_eval_add, linear_extension_single, linear_extension_single]; ring
  have o : ∀ j, ρ (Pi.single j 1) = 1 := fun j => sub_eq_zero.1 (F.reg _ (by
    rw [mul_sub, ← r2, if_neg (by simpa using n 0 j), frame_coordinate_eval_eq_one]; simp))
  rw [F.series_eq_constant_add_uniformizer_mul r1 u a r2, Finset.sum_image fun i _ j _ e => by_contra fun c => by simpa [c] using congrFun e i]
  simp only [o, linear_extension_single, one_mul, add_sub_cancel]
theorem coefficient_quotient_mem_ideal {𝔦 : Ideal A} (h : F.π ∈ 𝔦) (q : ∀ j, F.q (j + 1) ∈ 𝔦) (i j : Fin m) (K : Fin m → ℕ) (r : A)
    (e : F.co (K + map_bilinear_expression i + map_bilinear_expression j) = F.π * r) : r ∈ 𝔦 := by
  rw [co, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Pi.add_apply, show map_bilinear_expression j j = 1 by simp, exists_polynomial_eval_sum_det, mul_assoc, ← sub_eq_zero,
    ← mul_sub] at e
  rw [← sub_eq_zero.1 (F.reg _ e)]
  by_cases c : i = j
  · exact 𝔦.mul_mem_right _ (by simpa [c] using q _)
  · refine 𝔦.mul_mem_left _ (Ideal.prod_mem _ (Finset.mem_erase.2 ⟨c, Finset.mem_univ i⟩) ?_)
    simpa [c, exists_polynomial_eval_sum_det] using 𝔦.mul_mem_right _ h
theorem dvd_sum_of_eventually_dvd_coeff {r : A} (g : ∀ a, r * a = 0 → a = 0) (d : ∀ I, r ∣ F.co I * a I)
    (n : ∀ k, ∀ᶠ I : Fin m → ℕ in cofinite, ∃ z ∈ F.J k, F.co I = r * z) : r ∣ F.S u a := by
  obtain ⟨b, evr_100, blm_100⟩ := F.galois_prime_set_estimate (a := fun I => F.co I * (local_congruence_of_intertwining u I * a I)) g (fun I => by
    rw [mul_left_comm]; exact (d I).mul_left _) fun k => (n k).mono fun I ⟨z, l, e⟩ =>
      ⟨_, Ideal.mul_mem_right _ _ l, by rw [e, mul_assoc]⟩
  obtain ⟨c, hc⟩ := F.tendsto_of_completion_fixed _ b evr_100
  exact ⟨c, F.lift_unique_of_jacobian (F.InvariantLieSubalgebra u a) (by simpa only [← blm_100] using hc.mul r)⟩
end InseparableResidueComparison
namespace PeriodGrowthBounds
open InseparableResidueComparison
variable (a : PeriodGrowthBounds R n m) (F : InseparableResidueComparison A) (x : R →+* A) (u : Fin m → A)
def exists_glued_residue_data : List (Fin m) → Matrix n n R
  | [] => 1
  | i :: l => (exists_glued_residue_data l).map (a.d i) + exists_glued_residue_data l * a.B i
theorem matrix_eq_period_product (c b : n) : a.Y F x u c b = F.S u fun I => x (a.exists_glued_residue_data (exists_eventual_affine_exponent I) c b) := by
  have : ∀ l : List (Fin m), (l.map a.o097893).prod (Pi.single c 1) = a.exists_glued_residue_data l c := fun l => by
    induction l with
    | nil => exact funext fun i => by by_cases e : c = i <;> simp [exists_glued_residue_data, e, one_apply]
    | cons i l ih => exact (congrArg (a.o097893 i) ih).trans rfl
  exact congrArg (F.S u) (funext fun I => congrArg x (congrFun (this (exists_eventual_affine_exponent I)) b))
theorem endomorphism_product_single {W : Type} [AddCommGroup W] {D : Fin m → AddMonoid.End W} (h : ∀ i j, Commute (D i) (D j)) (j : Fin m) :
    exists_uniform_valuation_bound_of_is_algebraic D (Pi.single j 1) = D j := by simpa [span_power_zero_eq_one] using matrix_pow_prod_add_single h 0 j
theorem projection_matrix_congruences : (∀ f, F.π ∣ a.lie_projection_bound_mono F x u f - x f) ∧ ∀ i j, F.π ∣ (a.Y F x u - 1) i j :=
  ⟨fun f => by simpa only [span_power_zero_eq_one] using! F.uniformizer_dvd_sum_sub_constant u fun I => x (exists_uniform_valuation_bound_of_is_algebraic a.differential_anticommutes_with_action I f), fun i j => by
    rw [← a.value_zero_eq_one F x, Matrix.sub_apply, matrix_eq_period_product, matrix_eq_period_product, sum_zero_eq_constant]; exact F.uniformizer_dvd_sum_sub_constant _ _⟩
theorem exists_first_order_expansion {𝔟 : Ideal A} {k : ℕ} (l : F.J k ≤ 𝔟) (h : ∀ i j K r, F.co (K + map_bilinear_expression i + map_bilinear_expression j) = F.π * r →
    r * (u i * u j) ∈ 𝔟) : (∀ f, ∃ e ∈ 𝔟, a.lie_projection_bound_mono F x u f = x f + F.π * (∑ j, u j * x (a.d j f) + e)) ∧
      ∃ e : Matrix n n A, (∀ i j, e i j ∈ 𝔟) ∧ a.Y F x u = 1 + F.π • (∑ j, u j • (a.B j).map x + e) := by
  refine ⟨fun f => by simpa only [span_power_zero_eq_one, endomorphism_product_single a.exists_approx_of_decomposition_invariant] using! F.first u (fun I => x (exists_uniform_valuation_bound_of_is_algebraic a.differential_anticommutes_with_action I f)) l h, ?_⟩
  choose e e1 e2 using fun c b => F.first u (fun I => la x b (exists_uniform_valuation_bound_of_is_algebraic a.o097893 I (Pi.single c 1))) l h
  refine ⟨of e, e1, Matrix.ext fun c b => (e2 c b).trans ?_⟩
  by_cases r : c = b <;> simp [span_power_zero_eq_one, endomorphism_product_single a.DirectSumDecomposition, la, connection_apply, Matrix.sum_apply, r, one_apply, mul_add]
theorem conjugation_basis_expansion (c : n → Matrix n n ℤ) (h : ∀ i k, a.B i * finite_type_countable_fibre_relations (c k) - finite_type_countable_fibre_relations (c k) * a.B i = ∑ l, a.B i l k • finite_type_countable_fibre_relations (c l))
    (k : n) : a.Y F x u * finite_type_countable_fibre_relations (c k) = (∑ l, a.Y F x u l k • finite_type_countable_fibre_relations (c l)) * a.Y F x u := by
  obtain ⟨-, a2⟩ := a.derivation_map_of_solution (u := exists_combined_theta_data u) (x := C.comp x) F.bounded_complexity_of_uniform_implication (α := 0) fun f => (deriv_coordinate_constant _).trans (by simp)
  obtain ⟨-, le_one_sub_inv_mul⟩ := a.subring_relation_lift F.analytic_matrix_lift_unique (x := C.comp x) (x' := x) (constant_coeff_invariant (u := u)) fun _ => constant_pair_mem_graph _
  obtain ⟨-, iterate_ack_le_higher_ack⟩ := a.subring_relation_lift F.exists_uniform_arithmetic_bound_1 (x := C.comp x) (x' := x) (rat_cast_single_one (u := u)) fun _ => F.ev_const _
  simp only [Pi.zero_apply, zero_add, zero_smul, Finset.sum_const_zero, mul_zero, sub_zero] at a2
  generalize a.Y F.zero_free_polydisc_iff_ring_bifiltration (C.comp x) (exists_combined_theta_data u) = P at *
  generalize a.lie_projection_bound_mono F.zero_free_polydisc_iff_ring_bifiltration (C.comp x) (exists_combined_theta_data u) = τ at *
  obtain ⟨β, hβ⟩ : ∃ β, ∑ j, (F.zero_free_polydisc_iff_ring_bifiltration.π * deriv_coordinate_ratio (exists_combined_theta_data u j)) • (a.B j).map τ = β := ⟨_, rfl⟩
  have b : ∀ k, ∑ l, β l k • finite_type_countable_fibre_relations (c l) = β * finite_type_countable_fibre_relations (c k) - finite_type_countable_fibre_relations (c k) * β := fun k => by
    simp only [← hβ, Matrix.sum_apply, Finset.sum_smul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      smul_mul_assoc, mul_smul_comm, ← smul_sub]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Matrix.ext fun r s => ?_
    have := congrArg τ (congrFun (congrFun (h j k) r) s)
    simp only [Matrix.sub_apply, mul_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply, map_sub, map_sum, map_mul, map_intCast,
      smul_eq_mul, mul_assoc, ← Finset.mul_sum] at this ⊢
    rw [this]
  have r : ∀ {Γ : Subring (A⟦X⟧ × A)} {Q : Matrix n n A}, (∀ i j, (P i j, Q i j) ∈ Γ) → ∀ i j,
      ((P * finite_type_countable_fibre_relations (B := A⟦X⟧) (c k)) i j, (Q * finite_type_countable_fibre_relations (B := A) (c k)) i j) ∈ Γ ∧ (((∑ l, P l k • finite_type_countable_fibre_relations (B := A⟦X⟧) (c l)) * P) i j,
        ((∑ l, Q l k • finite_type_countable_fibre_relations (B := A) (c l)) * Q) i j) ∈ Γ := fun {Γ Q} t i j =>
    ⟨paired_matrix_mul_mem t (fun i j => intCast_mem Γ (c k i j)) i j, paired_matrix_mul_mem (fun i j => by
      rw [Matrix.sum_apply, Matrix.sum_apply, prod_mk_sum]
      exact sum_mem fun l _ => mul_mem (t l k) (intCast_mem Γ (c l i j))) t i j⟩
  have z : (P * finite_type_countable_fibre_relations (c k) - (∑ l, P l k • finite_type_countable_fibre_relations (c l)) * P).map deriv_coordinate_ratio =
      β * (P * finite_type_countable_fibre_relations (c k) - (∑ l, P l k • finite_type_countable_fibre_relations (c l)) * P) := by
    rw [Matrix.map_sub _ (map_sub (deriv_coordinate_ratio (A := A))), derivation_map_matrix_mul, derivation_map_matrix_mul, show (finite_type_countable_fibre_relations (c k)).map (deriv_coordinate_ratio (A := A)) = 0 from
      Matrix.ext fun i j => (deriv_coordinate_ratio (A := A)).map_intCast (c k i j), show (∑ l, P l k • finite_type_countable_fibre_relations (c l)).map deriv_coordinate_ratio = ∑ l, P.map deriv_coordinate_ratio l k • finite_type_countable_fibre_relations (c l) by
        ext i j : 2; simp [Matrix.sum_apply, mul_comm], a2, hβ]
    simp only [mul_apply (M := β), Finset.sum_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm (β _ _), mul_smul, ← Finset.smul_sum, b, smul_sub, Finset.sum_sub_distrib, sub_mul, mul_sub,
      Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_zero, add_zero, sub_add_cancel]
  refine Matrix.ext fun i j => F.eval_polynomial_substitution (r iterate_ack_le_higher_ack i j).1 (r iterate_ack_le_higher_ack i j).2 (F.exists_bounded_local_ideal_expansion
    (g := fun i => (P * finite_type_countable_fibre_relations (c k) - (∑ l, P l k • finite_type_countable_fibre_relations (c l)) * P : Matrix n n A⟦X⟧) i j) (fun i => ?_) (fun I s i => ?_) i)
  · refine Eq.trans (sub_mem (r le_one_sub_inv_mul i j).1 (r le_one_sub_inv_mul i j).2) ?_
    simp [value_zero_eq_one, one_apply]
  · exact (congrArg (· ∈ I) (congrFun (congrFun z i) j)).mpr (sum_mem fun c _ => I.mul_mem_left _ (s c))
end PeriodGrowthBounds

section
variable {I : Ideal A} [IsAdicComplete I A] (hp : p.Prime) (differential_lie_comparison_reindex : (p : A) ∈ I)
theorem is_unit_of_adic_congruence {a b : A} (h : IsUnit a) (l : b ∈ I) : IsUnit (a + b) := by
  obtain ⟨w, rfl⟩ := h
  simpa [mul_add, mul_left_comm w.1, add_comm] using
    w.isUnit.mul (Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot I l) w⁻¹.1)
include differential_lie_comparison_reindex in
theorem is_unit_nat_cast_of_inv_mem {k : ℕ} (h : k.Coprime p) : IsUnit (k : A) := by
  obtain ⟨a, b, e⟩ := (isCoprime_iff_coprime.2 h).intCast (R := A)
  rw [Int.cast_natCast, Int.cast_natCast] at e
  exact isUnit_of_mul_isUnit_right (eq_add_neg_of_add_eq e ▸ is_unit_of_adic_congruence isUnit_one (neg_mem (I.mul_mem_left b differential_lie_comparison_reindex)))
include hp differential_lie_comparison_reindex
theorem nat_cast_eq_prime_pow_mul_unit {k : ℕ} (h : k ≠ 0) : ∃ w : Aˣ, (k : A) = p ^ k.factorization p * w :=
  ⟨(is_unit_nat_cast_of_inv_mem differential_lie_comparison_reindex (coprime_ordCompl hp h).symm).unit, by
    rw [IsUnit.unit_spec, ← cast_pow, ← cast_mul, ordProj_mul_ordCompl_eq_self]⟩
theorem witt_character_expansion (o : p ≠ 2) (k : ℕ) : ∃ (v : ℕ) (w : Aˣ), 2 * v ≤ k ∧ ((k + 1)! : A) = p ^ v * w := by
  obtain ⟨w, e⟩ := nat_cast_eq_prime_pow_mul_unit hp differential_lie_comparison_reindex (factorial_ne_zero (k + 1))
  refine ⟨_, w, ?_, e⟩
  have := Fact.mk hp
  have := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (Nat.add_one_ne_zero k)
  have := Nat.mul_le_mul_right (padicValNat p (k + 1)!) (show 2 ≤ p - 1 by have := hp.two_le; omega)
  rw [factorization_def _ hp]; omega
def adic_complete_of_valuation_convergence (r : IsRegular (p : A)) {π : A} (g : IsRegular π) {q : ℕ → A} (h : ∀ j, (j + 1)! • q j = π ^ j)
    (z : ∀ k, ∀ᶠ j in atTop, q j ∈ I ^ k) : InseparableResidueComparison A where
  J := (I ^ ·)
  haus _ := eq_zero_of_mem_all_ideal_powers
  tendsto_of_completion_fixed _ _ := exists_weighted_bounds_of_projective_orbit
  aeval_mem_span_of_quotient_span k a e := (nat_cast_eq_prime_pow_mul_unit hp differential_lie_comparison_reindex k.succ_ne_zero).elim fun w t => ((r.pow _).mul w.isRegular).2
    ((congrArg (a * ·) (t.symm.trans (cast_succ k))).trans (e.trans (zero_mul _).symm))
  π := π
  reg a e := g.1 (by simpa using e)
  q := q
  hq := h
  number_field_evaluation_estimate k := cofinite_eq_atTop ▸ z k
theorem deriv_eval_eq_sum_linear_coeff_mul_deriv (o : p ≠ 2) : ∃ q : ℕ → A, ∀ j, (j + 1)! • q j = (p : A) ^ j ∧ (p : A) ^ ((j + 1) / 2) ∣ q j := by
  choose v w h e using witt_character_expansion hp differential_lie_comparison_reindex o
  exact ⟨fun j => p ^ (j - v j) * (w j)⁻¹.1, fun j => ⟨by
    rw [nsmul_eq_mul, e, mul_mul_mul_comm, Units.mul_inv, mul_one, ← pow_add, add_tsub_cancel_of_le (by have := h j; omega)],
    (pow_dvd_pow _ (by have := h j; omega)).mul_right _⟩⟩
omit hp differential_lie_comparison_reindex in
theorem exists_lift_of_jacobian_ne_zero (G : (n → A) → n → A) {L : Matrix n n A} (hL : IsUnit L.det)
    (h : ∀ k u z, (∀ i, z i ∈ I ^ k) → ∀ i, (G (u + z) - G u - L *ᵥ z) i ∈ I ^ (k + 1)) : ∃! u, G u = 0 := by
  have mv : ∀ k (M : Matrix n n A) z, (∀ i, z i ∈ I ^ k) → ∀ i, (M *ᵥ z) i ∈ I ^ k := fun k M z t i =>
    sum_mem fun j _ => Ideal.mul_mem_left _ _ (t j)
  obtain ⟨s, hs⟩ : ∃ s : ℕ → n → A, ∀ k, s (k + 1) = s k + -L⁻¹ *ᵥ G (s k) := ⟨Nat.rec 0 fun _ u => u + -L⁻¹ *ᵥ G u, fun _ => rfl⟩
  have g : ∀ k i, G (s k) i ∈ I ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have := h k (s k) _ (mv k (-L⁻¹) _ ih)
      rwa [← hs, mulVec_mulVec, mul_neg, mul_nonsing_inv _ hL, neg_mulVec, one_mulVec, sub_neg_eq_add, sub_add_cancel] at this
  choose u hu using fun i => IsPrecomplete.prec (I := I) inferInstance (f := fun k => s k i) fun {k l} t => by
    induction t with
    | refl => rfl
    | step t ih => exact ih.trans (SModEq.sub_mem.2 (by simpa [hs] using Ideal.pow_le_pow_right t (mv _ _ _ (g _) i))).symm
  refine existsUnique_of_exists_of_unique ⟨u, funext fun i => eq_zero_of_mem_all_ideal_powers (I := I) fun k => ?_⟩ fun v w wed_100 hw =>
    (sub_eq_zero.1 (funext fun i => eq_zero_of_mem_all_ideal_powers (I := I) fun k => ?_)).symm
  · have t : ∀ i, (u - s k) i ∈ I ^ k := fun i => by simpa using SModEq.sub_mem.1 (hu i k).symm
    simpa using add_mem (add_mem (Ideal.pow_le_pow_right k.le_succ (h k (s k) _ t i)) (mv k L _ t i)) (g k i)
  · induction k generalizing i with
    | zero => simp
    | succ k ih => simpa [wed_100, hw, nonsing_inv_mul _ hL, neg_mulVec, mulVec_neg] using mv _ (-L⁻¹) _ (h k v _ ih) i
end
theorem adic_complete_of_nilpotent {I : Ideal A} (h : IsNilpotent I) : IsAdicComplete I A := by
  obtain ⟨N, h⟩ := h
  have e : ∀ k, N ≤ k → I ^ k • (⊤ : Submodule A A) = ⊥ := fun k l => by rw [pow_eq_zero_of_le l h]; simp
  exact { haus' := fun x t => SModEq.bot.1 (e N le_rfl ▸ t N)
          prec' := fun f t => ⟨f N, fun k => (le_total k N).elim t fun l => by
            have := t l
            rw [e _ le_rfl, SModEq.bot] at this
            rw [this]⟩ }
variable (p) in
def SplitInvariantFrame (t : Fin m → R) : Prop := ∀ (B : Type) [CommRing B] (I : Ideal B), IsAdicComplete I B → (p : B) ∈ I →
  ∀ (x : R →+* B) (τ : Fin m → B), (∀ i, τ i - x (t i) ∈ I) → ∃! x' : R →+* B, (∀ f, x' f - x f ∈ I) ∧ ∀ i, x' (t i) = τ i
variable {t : Fin m → R} (e : SplitInvariantFrame p t) {I : Ideal A} (differential_lie_comparison_reindex : (p : A) ∈ I) {x x' : R →+* A}
include e differential_lie_comparison_reindex
theorem SplitInvariantFrame.ext [IsAdicComplete I A] (h : ∀ f, x' f - x f ∈ I) (k : ∀ i, x' (t i) = x (t i)) : x' = x :=
  (e A I ‹_› differential_lie_comparison_reindex x _ fun i => h (t i)).unique ⟨h, fun _ => rfl⟩ ⟨fun _ => by simp, fun i => (k i).symm⟩
variable [IsHausdorff I A] {δ : R →+ A} (h : ∀ f g, δ (f * g) = x f * δ g + x g * δ f)
include h
open TrivSqZeroExt in
theorem SplitInvariantFrame.exists_binomial_sum_coefficients (z : ∀ i, δ (t i) = 0) (f : R) : δ f = 0 := eq_zero_of_mem_all_ideal_powers (I := I) fun k => by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have n : IsNilpotent (Ideal.Quotient.mk (I ^ k) p) :=
    ⟨k, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow differential_lie_comparison_reindex k)⟩
  generalize Ideal.Quotient.mk (I ^ k) = π at n
  obtain ⟨y, hy⟩ : ∃ y : R →+* DualNumber (A ⧸ I ^ k), ∀ f, y f = inl (π (x f)) + inr (π (δ f)) :=
    ⟨{ toFun f := inl (π (x f)) + inr (π (δ f))
       map_one' := by simp [show δ 1 = 0 by simpa using h 1 1]
       map_mul' f g := TrivSqZeroExt.ext (by simp) (by simp [h, mul_comm])
       map_zero' := by simp
       map_add' f g := TrivSqZeroExt.ext (by simp) (by simp) }, fun _ => rfl⟩
  have := adic_complete_of_nilpotent (I := .span {(p : DualNumber (A ⧸ I ^ k)), DualNumber.eps}) ((Ideal.FG.isNilpotent_iff_le_nilradical
    (Submodule.fg_span (by simp))).2 (Ideal.span_le.2 (Set.pair_subset (mem_nilradical.2 (by
      simpa only [map_natCast] using n.map (inlHom _ _))) (mem_nilradical.2 ⟨2, (sq _).trans DualNumber.eps_mul_eps⟩))))
  simpa [hy] using congrArg (fun z : R →+* DualNumber (A ⧸ I ^ k) => (z f).snd) (e.ext (x' := y)
    (I := .span {(p : DualNumber (A ⧸ I ^ k)), DualNumber.eps}) (x := (inlHom _ _).comp (π.comp x))
    (Ideal.subset_span (.inl rfl)) (fun f => Ideal.mem_span_pair.2 ⟨0, inl (π (δ f)), TrivSqZeroExt.ext (by simp [hy])
      (by simp [hy])⟩) fun i => by simp [hy, z])
theorem SplitInvariantFrame.value_direct_sum_ge_log_card {d : Fin m → DualDerivationBasis R} (dt : ∀ i j, d i (t j) = if i = j then 1 else 0) (f : R) :
    δ f = ∑ j, δ (t j) * x (d j f) := sub_eq_zero.1 (e.exists_binomial_sum_coefficients differential_lie_comparison_reindex (x := x) (δ := .mk' (fun f => δ f - ∑ j, δ (t j) * x (d j f))
  fun f g => by simp only [map_add, mul_add, Finset.sum_add_distrib]; ring) (fun f g => by
    simp only [AddMonoidHom.mk'_apply, h, Derivation.leibniz, smul_eq_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib,
      mul_left_comm (δ _), ← Finset.mul_sum]
    ring) (fun i => by simp [dt, apply_ite x]) f)

end finite_scale_index.SelfAdjointLieProjection
