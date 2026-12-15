module

public import P.AevalPderivPolynomialAeval_M52119

@[expose] public section

open Corollaries_1 AbcStatement_1 UpperHalfPlane Matrix Real NumberField IsDedekindDomain Module Filter Topology
open Function.Periodic ModularForm
open scoped MatrixGroups Classical Manifold

namespace PrimeValuations.B
noncomputable section
variable {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)} {x z : L}

theorem finite_place_order_mul (hx : x ≠ 0) (hz : z ≠ 0) : finite_place_order w (x * z) = finite_place_order w x + finite_place_order w z := by
  simp only [finite_place_order, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hz), neg_add]

theorem finite_place_order_pow_1 (x : L) (n : ℕ) : finite_place_order w (x ^ n) = n * finite_place_order w x := by
  simp [finite_place_order, WithZero.log_pow]

theorem finite_place_order_inv_3 (x : L) : finite_place_order w x⁻¹ = -finite_place_order w x := by simp [finite_place_order]

theorem finite_place_order_nonneg_iff : 0 ≤ finite_place_order w x ↔ w.valuation L x ≤ 1 := by
  by_cases h : x = 0
  · simp [h, finite_place_order]
  · rw [← WithZero.log_le_log ((Valuation.ne_zero_iff _).2 h) one_ne_zero, finite_place_order]; simp

theorem finite_place_order_factorial_le (e1 : 1 ≤ weighted_idempotent_presentation w) (μ : ℕ) : finite_place_order w (μ.factorial : L) ≤ μ * weighted_idempotent_presentation w := by
  have := w.isPrime
  have analytic_at_of_local_condition : ringChar (𝓞 L ⧸ w.asIdeal) ≠ 0 := fun h => by simp [weighted_idempotent_presentation, h, finite_place_order] at e1
  have : Fact (ringChar (𝓞 L ⧸ w.asIdeal)).Prime :=
    ⟨(CharP.char_is_prime_or_zero (𝓞 L ⧸ w.asIdeal) _).resolve_right analytic_at_of_local_condition⟩
  obtain ⟨v, t, mul_le_small_rpow, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd μ.factorial_ne_zero _ this.out.ne_one
  have v1 : v ≤ μ := ((padicValNat_dvd_iff_le μ.factorial_ne_zero).1 ⟨t, e⟩).trans (padicValNat_factorial_le _ μ)
  have t1 : w.valuation L (t : L) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L), HeightOneSpectrum.valuation_eq_one_iff_notMem,
      ← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ringChar.spec]
    exact mul_le_small_rpow
  rw [e, Nat.cast_mul, Nat.cast_pow, finite_place_order_mul (pow_ne_zero _ (by exact_mod_cast analytic_at_of_local_condition)) (by
    rintro h; simp [h] at t1), finite_place_order_pow_1, finite_place_order.eq_def w (t : L), t1, WithZero.log_one, neg_zero, add_zero]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast v1) (zero_le_one.trans e1)

theorem exists_local_denominator (w : HeightOneSpectrum (𝓞 L)) (j : L) : ∃ s : L, s ≠ 0 ∧ w.valuation L s ≤ 1 ∧
    w.valuation L (s * j) ≤ 1 ∧ (finite_place_order w s : ℝ) ≤ max 0 (-(finite_place_order w j : ℝ)) := by
  by_cases h : 0 ≤ finite_place_order w j
  · exact ⟨1, one_ne_zero, by simp, by simpa using finite_place_order_nonneg_iff.1 h, by simp [finite_place_order]⟩
  · have : j ≠ 0 := fun e => h (by simp [e, finite_place_order])
    exact ⟨j⁻¹, inv_ne_zero this, finite_place_order_nonneg_iff.1 (by rw [finite_place_order_inv_3]; omega), by simp [this], by simp [finite_place_order_inv_3]⟩

def finite_place_weight_condition (b : HeightOneSpectrum (𝓞 L) → ℝ) (x : ℝ) : Prop := b.support.Finite ∧ paired_frame_bound_of_det b ≤ x

variable {a b : HeightOneSpectrum (𝓞 L) → ℝ} {s t : ℝ}

theorem finite_support_mul_log_norm (h : a.support.Finite) :
    (Function.support fun w => a w * log (Ideal.absNorm w.asIdeal)).Finite :=
  h.subset (Function.support_mul_subset_left _ _)

theorem finite_place_weight_condition.add (h : finite_place_weight_condition a s) (h' : finite_place_weight_condition b t) : finite_place_weight_condition (fun w => a w + b w) (s + t) :=
  ⟨(h.1.union h'.1).subset (Function.support_add _ _), by
    simp only [paired_frame_bound_of_det, add_mul]
    rw [finsum_add_distrib (finite_support_mul_log_norm h.1) (finite_support_mul_log_norm h'.1), add_div]
    exact add_le_add h.2 h'.2⟩

theorem frame_bound_smul (c : ℝ) : paired_frame_bound_of_det (fun w => c * a w) = c * paired_frame_bound_of_det a := by
  simp only [paired_frame_bound_of_det, mul_assoc, ← mul_finsum, mul_div_assoc]

theorem finite_place_weight_condition.mul (h : finite_place_weight_condition a s) {c : ℝ} (c0 : 0 ≤ c) : finite_place_weight_condition (fun w => c * a w) (c * s) :=
  ⟨h.1.subset (Function.support_mul_subset_right _ _), (frame_bound_smul c).trans_le (mul_le_mul_of_nonneg_left h.2 c0)⟩

theorem finite_place_weight_condition.le (h : finite_place_weight_condition b s) (h0 : ∀ w, 0 ≤ a w) (h1 : ∀ w, a w ≤ b w) : paired_frame_bound_of_det a ≤ s :=
  (div_le_div_of_nonneg_right (finsum_le_finsum (finite_support_mul_log_norm (h.1.subset fun w e z =>
    e (le_antisymm (z ▸ h1 w) (h0 w)))) (finite_support_mul_log_norm h.1) fun w =>
      mul_le_mul_of_nonneg_right (h1 w) (log_abs_norm_pos_1 w).le) (Nat.cast_nonneg _)).trans h.2

theorem paired_frame_bound_nonneg (h0 : ∀ w, 0 ≤ a w) : 0 ≤ paired_frame_bound_of_det a :=
  div_nonneg (finsum_nonneg fun w => mul_nonneg (h0 w) (log_abs_norm_pos_1 w).le) (Nat.cast_nonneg _)

theorem finite_support_of_order_zero_imp_zero (x : L) (h : ∀ w, finite_place_order w x = 0 → a w = 0) : a.support.Finite :=
  (finite_order_support x).subset fun w e z => e (h w z)

theorem height_controls_places (j : L) : 0 ≤ ht j ∧ ∑ φ : L →+* ℂ, log⁺ ‖φ j‖ ≤ finrank ℚ L * ht j ∧
    finite_place_weight_condition (fun w => max 0 (-(finite_place_order w j : ℝ))) (ht j) := by
  have d : (0 : ℝ) < finrank ℚ L := by exact_mod_cast finrank_pos
  have e := finrank_mul_height_eq_place_sum j
  have a : 0 ≤ ∑ φ : L →+* ℂ, log⁺ ‖φ j‖ := Finset.sum_nonneg fun _ _ => posLog_nonneg
  have b := finsum_nonneg fun w : HeightOneSpectrum (𝓞 L) =>
    mul_nonneg (le_max_left 0 (-(finite_place_order w j : ℝ))) (log_abs_norm_pos_1 w).le
  exact ⟨nonneg_of_mul_nonneg_right (by linarith) d, by linarith, finite_support_of_order_zero_imp_zero j fun w h => by simp [h],
    (div_le_iff₀' d).2 (by linarith)⟩

theorem exists_multiset_conjugate_factors (E : Ext) (ι : L →+* ℂ) {ξ : ℂ} (h : ∀ O : ValuationSubring ℂ, (∀ x, ι x ∈ O) → ξ ∈ O) :
    ∃ (d : ℕ) (x : L), 0 < d ∧ ∀ φ : L →+* ℂ, ∃ t : Multiset ℂ, t.card = d ∧ φ x = t.prod ∧
      ∀ z ∈ t, ∃ σ : ℂ ≃+* ℂ, (∀ y, σ (ι y) = φ y) ∧ σ ξ = z := by
  obtain ⟨q, local_congruence_of_intertwining, ir, e⟩ : ∃ q : Polynomial L, q.Monic ∧ Irreducible q ∧ q.eval₂ ι ξ = 0 := by
    let := ι.toAlgebra
    have a : ξ ∈ (integralClosure (Subring.closure ((integralClosure L ℂ).toSubring : Set ℂ)) ℂ).toSubring := by
      rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
      exact fun V => h V.1 fun x => V.2 ((integralClosure L ℂ).algebraMap_mem x)
    rw [Subring.closure_eq] at a
    have b : IsIntegral L ξ := isIntegral_trans (A := integralClosure L ℂ) ξ a
    exact ⟨_, minpoly.monic b, minpoly.irreducible b, minpoly.aeval L ξ⟩
  have := Fact.mk ir
  have := (AdjoinRoot.powerBasis ir.ne_zero).finite
  have := NumberField.of_module_finite L (AdjoinRoot q)
  refine ⟨q.natDegree, (-1) ^ q.natDegree * q.coeff 0, ir.natDegree_pos, fun φ => ⟨(q.map φ).roots,
    by rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, Polynomial.natDegree_map], ?_, fun z hz => ?_⟩⟩
  · rw [map_mul, ← Polynomial.coeff_map, (IsAlgClosed.splits _).coeff_zero_eq_prod_roots_of_monic (local_congruence_of_intertwining.map φ),
      Polynomial.natDegree_map, map_pow, map_neg, map_one, ← mul_assoc, ← mul_pow]
    simp
  · obtain ⟨σ, hσ⟩ := (E _ (AdjoinRoot.lift ι ξ e)).1 (AdjoinRoot.lift φ z
      ((Polynomial.eval_map φ z).symm.trans (Polynomial.isRoot_of_mem_roots hz)))
    exact ⟨σ, fun y => by simpa using hσ (AdjoinRoot.of q y), by simpa using hσ (AdjoinRoot.root q)⟩

def valuation_extension_compatible_2 (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)) (O : ValuationSubring ℂ) : Prop :=
  ∀ x, ι x ∈ O ↔ w.valuation L x ≤ 1

theorem exists_height_bound_of_log_norm_le (E : Ext) (W : weierstrass_reduction_condition_6) (ι : L →+* ℂ) {ξ : ℂ} (h_loc_24935 : ξ ≠ 0)
    (h : ∀ O : ValuationSubring ℂ, (∀ x, ι x ∈ O) → ξ ∈ O) (F : (L →+* ℂ) → ℝ)
    (hF : ∀ φ (σ : ℂ ≃+* ℂ), (∀ y, σ (ι y) = φ y) → log ‖σ ξ‖ ≤ F φ) :
    ∃ o, finite_place_weight_condition o ((∑ φ, F φ) / finrank ℚ L) ∧
      ∀ w c, c ≠ 0 → (∀ O, valuation_extension_compatible_2 ι w O → ι c * ξ ∈ O) → 0 ≤ finite_place_order w c + o w := by
  obtain ⟨d, x, d0, H⟩ := exists_multiset_conjugate_factors E ι h
  have d1 : (0 : ℝ) < d := by positivity
  obtain ⟨t, t1, t2, matrix_submodule_bound_combined⟩ := H ι
  have x0 : x ≠ 0 := fun e => Multiset.prod_ne_zero (fun z => by
    obtain ⟨σ, -, z⟩ := matrix_submodule_bound_combined 0 z
    exact (map_ne_zero σ).2 h_loc_24935 z) (by rw [← t2, e, map_zero])
  refine ⟨fun w => (d : ℝ)⁻¹ * finite_place_order w x, ⟨finite_support_of_order_zero_imp_zero x fun w e => by simp [e], ?_⟩, fun w c c0 hc => ?_⟩
  · rw [frame_bound_smul, paired_frame_bound_of_det, sum_order_log_norm_eq_sum_log_embeddings_1 x0, ← mul_div_assoc, Finset.mul_sum]
    gcongr with φ
    obtain ⟨t, t1, t2, matrix_submodule_bound_combined⟩ := H φ
    rw [inv_mul_le_iff₀ d1, log_le_iff_le_exp (norm_pos_iff.2 ((map_ne_zero φ).2 x0)), exp_nat_mul, t2, ← t1]
    have : ∀ z ∈ t, ‖z‖ ≤ exp (F φ) := fun z hz => by
      obtain ⟨σ, a, rfl⟩ := matrix_submodule_bound_combined z hz
      exact (le_exp_log _).trans (exp_le_exp.2 (hF φ σ a))
    clear t1 t2 matrix_submodule_bound_combined
    induction t using Multiset.induction_on with
    | empty => simp
    | cons z t ih =>
      rw [Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ']
      exact mul_le_mul (this z (by simp)) (ih fun z hz => this z (by simp [hz])) (norm_nonneg _) (exp_nonneg _)
  · obtain ⟨O, hO⟩ := (W L).2.2.2 ι w
    have : ι (c ^ d * x) ∈ O := by
      rw [map_mul, map_pow, t2, ← t1, show ι c ^ t.card * t.prod = (t.map (ι c * ·)).prod by
        rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id']]
      refine multiset_prod_mem _ fun z hz => ?_
      obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 hz
      obtain ⟨σ, a, rfl⟩ := matrix_submodule_bound_combined u hu
      rw [← a, ← map_mul]
      exact hc (O.comap σ.toRingHom) fun y => (iff_of_eq (congrArg (· ∈ O) (a y))).trans (hO y).1
    rw [(hO _).1, ← finite_place_order_nonneg_iff, finite_place_order_mul (pow_ne_zero _ c0) x0, finite_place_order_pow_1] at this
    refine nonneg_of_mul_nonneg_right ?_ d1
    rw [mul_add, mul_inv_cancel_left₀ d1.ne']
    exact_mod_cast this

variable {ι : L →+* ℂ} {O : ValuationSubring ℂ}

theorem sub_mem_nonunits_and_div_integral (h : valuation_extension_compatible_2 ι w O) {k : ℕ} {u v : ℂ} (c : congruent_at_prime ι w k u v) (shifted_commutator_sandwich_eq_zero : 1 ≤ k)
    (hx : w.valuation L x = WithZero.exp (-1)) : u - v ∈ O.nonunits ∧ (u - v) / ι x ^ k ∈ O := by
  obtain ⟨a, e, l⟩ := c
  rw [← e, ← map_pow, ← map_div₀, h, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀, h, map_div₀, map_pow, hx,
    ← WithZero.exp_nsmul, map_inv₀, not_le]
  refine ⟨or_iff_not_imp_left.2 fun a0 => (one_lt_inv₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2
    fun z => a0 (by simp [z])))).2 (l.trans_lt ?_), div_le_one_of_le₀ (by simpa using l) zero_le⟩
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega

theorem c_four_mem_of_discriminant_mem (P : DifferentialGeneratingSystem) (h : modular_discriminant P.τ ∈ O) : P.c₄ ∈ O := by
  rw [← modular_polynomial_condition_holds, modular_value_1, ← P.scaled_ball_mean_le_integral, show P.u ^ 6 = (P.u ^ 2) ^ 3 by ring, ← div_pow, ← DifferentialGeneratingSystem.c₄] at h
  refine (O.mem_or_inv_mem _).elim id fun i => ?_
  by_cases z : P.c₄ = 0
  · exact z ▸ zero_mem O
  · convert mul_mem h (pow_mem i 2) using 1
    field_simp

theorem rational_matrix_bound_of_local_reduction (E : Ext) (W : weierstrass_reduction_condition_6) (hL : dedekind_prime_ideal_condition_2) (h_loc_20694 : Loc) : rational_matrix_bound_3 := by
  intro p hp i y U h_le_8046 mixed_anticommutator_eq_scaled_delta y2 c L _ _ ι τ P j j' hj hj' c1 c2 s k hs
  obtain ⟨N, A, r, b, β, n, m, R, C⟩ := hL p i y h_le_8046 mixed_anticommutator_eq_scaled_delta y2
  have p0 := hp.out.pos
  choose μ def_101 ist_100 matrix_criterion_of_valuation_reduction using fun t => C.order U τ t c
  have d := modular_family_differentiable C.toCore c τ
  have J := upper_half_plane_value_ne_zero_of_non_cm c2
  obtain ⟨ρ, family_projection_1, h_loc_7310, e⟩ := exists_limit_of_hecke_vanishing p0 d (def_101 _) J
  obtain ⟨-, -, -, -, -, z⟩ := iterate_hecke_factorial p d (def_101 P.τ)
  replace matrix_criterion_of_valuation_reduction := matrix_criterion_of_valuation_reduction P.τ
  generalize μ P.τ = ν at h_loc_7310 e z matrix_criterion_of_valuation_reduction
  have h_loc_24935 : (-p : ℂ) ^ ν * (ρ * upper_half_plane_value_1 P.τ ^ ν) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by simpa using p0.ne')) (mul_ne_zero family_projection_1 (pow_ne_zero _ J))
  have ha : A ≤ 10 ^ 8 * N * p := C.pole.trans (le_of_eq (by ring))
  have pair_eq_code_of_equality : (ν.factorial : L) ≠ 0 := by exact_mod_cast ν.factorial_ne_zero
  have ideal_multiplicity_le : ∀ (O : ValuationSubring ℂ) (s s' : L), ι s ∈ O → ι (s * j) ∈ O → ι s' ∈ O → ι (s' * j') ∈ O →
      ι (s' ^ (10 ^ 8 * N + ν) * (s ^ (10 ^ 8 * N) * ν.factorial)) * ((-p) ^ ν * (ρ * upper_half_plane_value_1 P.τ ^ ν)) ∈ O := by
    intro O s s' a1 a2 a3 le_one_sub_inv_mul
    rw [map_mul, hj] at a2
    rw [map_mul, hj'] at le_one_sub_inv_mul
    have := ((scaled_family_valuation_condition C.toCore c ha a1 a2).aev_100 p0 ν).val p0 (a := 10 ^ 8 * N + ν) (by rw [add_mul]; omega) a3 le_one_sub_inv_mul
    rw [iterate_hecke_transform_const_mul _ d] at this
    simpa only [e, map_mul, map_pow, map_natCast, mul_assoc] using this
  obtain ⟨o, h1, h2⟩ := exists_height_bound_of_log_norm_le E W ι h_loc_24935 (fun O h => by
      have := mul_mem (h (ν.factorial : L)⁻¹) (ideal_multiplicity_le O 1 1 (h _) (h _) (h _) (h _))
      rwa [← mul_assoc, ← map_mul, one_pow, one_pow, one_mul, one_mul, inv_mul_cancel₀ pair_eq_code_of_equality, map_one,
        one_mul] at this)
    (fun φ => 2 * 10 ^ 35 * (ν + N) * (log⁺ ‖φ j‖ + log⁺ ‖φ j'‖ + log p ^ 3)) fun φ σ h => by
      simpa only [← hj, ← hj', h] using leading_derivative_estimate C c h_le_8046 J e h_loc_24935 z σ
  obtain ⟨t0, t1, t2⟩ := height_controls_places j
  obtain ⟨h_loc_14697, h_loc_9356, h_loc_18714⟩ := height_controls_places j'
  have e1 : ∀ w : HeightOneSpectrum (𝓞 L), (0 : ℝ) ≤ weighted_idempotent_presentation w := fun w => by
    exact_mod_cast zero_le_one.trans ((W L).1 w).1
  have I : ∀ l : ℕ, l.Prime → finite_place_weight_condition (fun w : HeightOneSpectrum (𝓞 L) =>
      if finite_place_order w (l : L) = 0 then 0 else weighted_idempotent_presentation w) (log l) := fun l h =>
    ⟨finite_support_of_order_zero_imp_zero l fun w h => by simp [h], ((W L).2.1 l h).le⟩
  have q : ∀ j : L, finite_place_weight_condition (fun w => if finite_place_order w j < 0 ∧ finite_place_order w (6 * p : L) = 0 then weighted_idempotent_presentation w else 0) (cont_diff_and_polynomial_of_linear_generators p j) ∧
      0 ≤ cont_diff_and_polynomial_of_linear_generators p j := fun j => ⟨⟨finite_support_of_order_zero_imp_zero j fun w h => by simp [h], le_rfl⟩,
        paired_frame_bound_nonneg fun w => by split_ifs; exacts [e1 w, le_rfl]⟩
  have is_compatible_lie_extension : (0 : ℝ) < N := by exact_mod_cast C.pos.1
  have key := (h1.add ((h_loc_18714.mul (c := 10 ^ 8 * N + ν) (by positivity)).add ((t2.mul (c := 10 ^ 8 * N)
    (by positivity)).add (((((I 2 Nat.prime_two).add (I 3 Nat.prime_three)).add (I p hp.out)).add
      ((q j).1.add (q j').1)).mul ν.cast_nonneg)))).le
    (a := fun w => N / 100 * ∑ Q ∈ s w, (lo y U τ Q.τ * k w Q : ℝ)) (fun w => by positivity) fun w => by
      have e2 := e1 w
      obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := hs w
      by_cases g : finite_place_order w (6 * p : L) = 0 ∧ 0 ≤ finite_place_order w j ∧ 0 ≤ finite_place_order w j'
      · obtain ⟨x, hx⟩ := w.valuation_exists_uniformizer L
        have x0 : x ≠ 0 := (Valuation.ne_zero_iff _).1 (hx ▸ WithZero.exp_ne_zero)
        have := h2 w (x ^ ∑ Q ∈ s w with lo y U τ Q.τ ≠ 0, k w Q * μ Q.τ)⁻¹
          (inv_ne_zero (pow_ne_zero _ x0)) fun O hO => by
            have lv := scaled_family_valuation_condition (O := O) (τ := τ) C.toCore c ha (one_mem O) (by
              rw [one_mul, ← hj, hO]; exact finite_place_order_nonneg_iff.1 g.2.1)
            simp only [one_pow, one_mul] at lv
            have := h_loc_20694 O p A (R U τ) h_le_8046 (by
                simpa only [map_inv₀, map_mul, map_ofNat, map_natCast] using
                  (hO _).2 (finite_place_order_nonneg_iff.1 (show 0 ≤ finite_place_order w (6 * p : L)⁻¹ by rw [finite_place_order_inv_3]; omega)))
              lv P {Q ∈ s w | lo y U τ Q.τ ≠ 0} (fun Q => μ Q.τ) (fun Q => ι x ^ k w Q) ν ρ
              (c_four_mem_of_discriminant_mem P (hj' ▸ (hO _).2 (finite_place_order_nonneg_iff.1 g.2.2))) (fun h => s1 (Finset.mem_filter.1 h).1)
              (Finset.forall_mem_insert _ _ _ |>.2 ⟨c2, fun Q h => (Set.nonempty_of_ncard_ne_zero
                (Finset.mem_filter.1 h).2).elim fun X a => non_cm_of_prescribed_factors c1 a.1⟩)
              (s2.mono (Finset.coe_subset.2 (Finset.insert_subset_insert _ (Finset.filter_subset _ _))))
              (fun Q h => by
                obtain ⟨-, -, -, shifted_commutator_sandwich_eq_zero, a, b, c⟩ := mul_vec_eq_zero_of_det_ne_zero Q (Finset.mem_filter.1 h).1
                exact ⟨⟨(sub_mem_nonunits_and_div_integral hO a shifted_commutator_sandwich_eq_zero hx).1, (sub_mem_nonunits_and_div_integral hO b shifted_commutator_sandwich_eq_zero hx).1, fun v v0 => (sub_mem_nonunits_and_div_integral hO (c v v0) le_rfl hx).1⟩,
                  (def_101 _).ge, pow_ne_zero _ ((map_ne_zero ι).2 x0), (sub_mem_nonunits_and_div_integral hO a shifted_commutator_sandwich_eq_zero hx).2, (sub_mem_nonunits_and_div_integral hO b shifted_commutator_sandwich_eq_zero hx).2⟩) h_loc_7310
            simp only [← pow_mul, Finset.prod_pow_eq_pow_sum] at this
            rw [map_inv₀, map_pow, mul_left_comm, ← div_eq_inv_mul]
            exact mul_mem (pow_mem (neg_mem (natCast_mem O p)) ν) this
        rw [finite_place_order_inv_3, finite_place_order_pow_1, finite_place_order.eq_def w x, hx, WithZero.log_exp, neg_neg, mul_one] at this
        refine le_add_of_le_of_nonneg (le_trans ?_ (le_neg_add_iff_le.1 (by exact_mod_cast this) :
          ((∑ Q ∈ s w with lo y U τ Q.τ ≠ 0, k w Q * μ Q.τ : ℕ) : ℝ) ≤ o w)) (by positivity)
        rw [Nat.cast_sum, Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_le_sum fun Q _ => ?_
        split_ifs with l
        · have : (N : ℝ) * lo y U τ Q.τ ≤ 100 * μ Q.τ := by exact_mod_cast ist_100 Q.τ
          push_cast
          nlinarith [mul_le_mul_of_nonneg_right this (k w Q).cast_nonneg]
        · simp [not_not.1 l]
      · obtain ⟨u, u0, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := exists_local_denominator w j
        obtain ⟨v, v0, v1, v2, v3⟩ := exists_local_denominator w j'
        have := h2 w _ (mul_ne_zero (pow_ne_zero _ v0) (mul_ne_zero (pow_ne_zero _ u0) pair_eq_code_of_equality)) fun O hO =>
          ideal_multiplicity_le O u v ((hO _).2 u1) ((hO _).2 mem_subfield_of_algebraic_sequence) ((hO _).2 v1) ((hO _).2 v2)
        rw [finite_place_order_mul (pow_ne_zero _ v0) (mul_ne_zero (pow_ne_zero _ u0) pair_eq_code_of_equality), finite_place_order_mul (pow_ne_zero _ u0) pair_eq_code_of_equality,
          finite_place_order_pow_1, finite_place_order_pow_1, add_comm] at this
        rw [Finset.sum_eq_zero fun Q h => (g ⟨(mul_vec_eq_zero_of_det_ne_zero Q h).1, (mul_vec_eq_zero_of_det_ne_zero Q h).2.1, (mul_vec_eq_zero_of_det_ne_zero Q h).2.2.1⟩).elim, mul_zero]
        refine this.trans ?_
        have f1 : (finite_place_order w (ν.factorial : L) : ℝ) ≤ ν * weighted_idempotent_presentation w := by exact_mod_cast finite_place_order_factorial_le ((W L).1 w).1 ν
        have f2 : finite_place_order w (6 * p : L) = finite_place_order w (2 : L) + finite_place_order w (3 : L) + finite_place_order w (p : L) := by
          rw [← finite_place_order_mul two_ne_zero three_ne_zero, ← finite_place_order_mul (by norm_num) (by exact_mod_cast p0.ne')]
          norm_num
        push_cast
        refine add_le_add le_rfl (add_le_add (le_of_le_of_eq (mul_le_mul_of_nonneg_left v3 (by positivity))
          (by ring)) (add_le_add (le_of_le_of_eq (mul_le_mul_of_nonneg_left triple_sub_one_mul_eq_zero (by positivity)) (by ring))
            (f1.trans (mul_le_mul_of_nonneg_left ?_ ν.cast_nonneg))))
        split_ifs <;> first | linarith | omega
  have D : (0 : ℝ) < finrank ℚ L := by exact_mod_cast finrank_pos
  have analytic_at_of_local_condition : (37 : ℝ) ≤ p := by exact_mod_cast h_le_8046
  have l1 : 1 ≤ log p := by
    rw [le_log_iff_exp_le (by positivity)]
    linarith [exp_one_lt_d9]
  have exists_square_decomposition_of_quartic := le_self_pow₀ l1 three_ne_zero
  have exi_119 : log (2 : ℕ) ≤ log p := log_le_log (by norm_num) (by push_cast; linarith)
  have exists_affine_fourth_power_repr : log (3 : ℕ) ≤ log p := log_le_log (by norm_num) (by push_cast; linarith)
  have bracket_quadratic_form_le := (q j).2
  have definable_formula_exists_arrays := (q j').2
  have h_loc_2383 := ν.cast_nonneg (α := ℝ)
  rw [frame_bound_smul, ← Finset.mul_sum, mul_div_assoc] at key
  generalize hT : ht j + ht j' + log p ^ 3 + cont_diff_and_polynomial_of_linear_generators p j + cont_diff_and_polynomial_of_linear_generators p j' = T
  have a1 : (∑ φ : L →+* ℂ, (log⁺ ‖φ j‖ + log⁺ ‖φ j'‖ + log p ^ 3)) / finrank ℚ L ≤ T := by
    rw [div_le_iff₀' D, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Embeddings.card L ℂ, nsmul_eq_mul, ← hT]
    nlinarith [mul_nonneg D.le bracket_quadratic_form_le, mul_nonneg D.le definable_formula_exists_arrays]
  have adjoint_relation_of_local_coordinates : 0 ≤ T := by linarith
  have a2 := key.trans (add_le_add (mul_le_mul_of_nonneg_left a1 (by positivity)) (add_le_add
    (mul_le_mul_of_nonneg_left (show ht j' ≤ T by linarith) (by positivity)) (add_le_add
      (mul_le_mul_of_nonneg_left (show ht j ≤ T by linarith) (by positivity))
      (mul_le_mul_of_nonneg_left (show _ ≤ 3 * T by linarith) h_loc_2383))))
  refine le_of_mul_le_mul_left ?_ is_compatible_lie_extension
  linarith [mul_le_mul_of_nonneg_right matrix_criterion_of_valuation_reduction adjoint_relation_of_local_coordinates, mul_nonneg is_compatible_lie_extension.le adjoint_relation_of_local_coordinates, mul_nonneg h_loc_2383 adjoint_relation_of_local_coordinates]

end
end PrimeValuations.B
