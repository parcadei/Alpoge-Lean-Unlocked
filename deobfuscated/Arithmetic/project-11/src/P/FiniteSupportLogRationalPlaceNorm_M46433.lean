import P.RowDependenceOrExistsInvertibleMinor_M90466

section

noncomputable section
namespace ExplicitBounds_1.CountingFieldsBounds_1
open w_arith w_arith.V w_arith.V.AlgebraicSpecialization_1
namespace intermediate_field_of_extension_laws
open _root_.NumberField Matrix Function

theorem rational_place_norm_some (q : Nat.Primes) (x : ℚ) : LocalArithmetic_1.rational_place_norm (some q) x =
    ((padicNorm (q : ℕ) x : ℚ) : ℝ) := rfl

theorem rational_place_norm_mul (exists_bihomogeneous_coordinates : LocalArithmetic_1.is_surjective_mod_prime.AbsoluteValueExtensionLaws) (w : Option Nat.Primes) (x y : ℚ) :
    LocalArithmetic_1.rational_place_norm w (x * y) = LocalArithmetic_1.rational_place_norm w x * LocalArithmetic_1.rational_place_norm w y := by
  rw [← exists_bihomogeneous_coordinates.1, ← exists_bihomogeneous_coordinates.1, ← exists_bihomogeneous_coordinates.1, map_mul]

theorem rational_place_norm_pos_1 (exists_bihomogeneous_coordinates : LocalArithmetic_1.is_surjective_mod_prime.AbsoluteValueExtensionLaws) (w : Option Nat.Primes) {x : ℚ} (hx : x ≠
    0) :
    0 < LocalArithmetic_1.rational_place_norm w x := by
  rw [← exists_bihomogeneous_coordinates.1]
  exact AbsoluteValue.pos _ hx

theorem finite_support_log_rational_place_norm (exists_bihomogeneous_coordinates : LocalArithmetic_1.is_surjective_mod_prime.AbsoluteValueExtensionLaws) {x : ℚ} (hx : x ≠ 0) :
    (support fun q : Nat.Primes => Real.log (LocalArithmetic_1.rational_place_norm (some q) x)).Finite :=
  (exists_bihomogeneous_coordinates.2.2 x hx).1.preimage (Option.some_injective _).injOn

theorem finite_support_log_place (exists_bihomogeneous_coordinates : LocalArithmetic_1.is_surjective_mod_prime.AbsoluteValueExtensionLaws) {B : Type} [Finite B] (h : B
    → ℚ)
    (J : Nat.Primes → B) : (support fun q : Nat.Primes => Real.log
        (LocalArithmetic_1.rational_place_norm (some q) (h (J q)))).Finite := by
  have hβ : ∀ β : B, (support
      fun q : Nat.Primes => Real.log (LocalArithmetic_1.rational_place_norm (some q) (h β))).Finite := by
    intro β
    by_cases h0 : h β = 0
    · convert Set.finite_empty
      ext q
      simp [h0, rational_place_norm_some]
    · exact finite_support_log_rational_place_norm exists_bihomogeneous_coordinates h0
  refine (Set.finite_iUnion hβ).subset fun q hq => Set.mem_iUnion.2 ⟨J q, hq⟩

theorem sum_log_finite_places_1 (exists_bihomogeneous_coordinates : LocalArithmetic_1.is_surjective_mod_prime.AbsoluteValueExtensionLaws) {x : ℚ} (hx : x ≠ 0) :
    ∑ᶠ q : Nat.Primes, Real.log (LocalArithmetic_1.rational_place_norm (some q) x) = -Real.log |(x : ℝ)| := by
  have h := (exists_bihomogeneous_coordinates.2.2 x hx).2.1
  rw [finsum_option (f :=
      fun w => Real.log (LocalArithmetic_1.rational_place_norm w x)) (finite_support_log_rational_place_norm exists_bihomogeneous_coordinates hx)] at h
  have h0 : LocalArithmetic_1.rational_place_norm none x = |(x : ℝ)| := rfl
  rw [h0] at h
  linarith

open Classical in
def prime_local_height {B τ : Type} (j : B → ℚ) (u : B → τ → ℚ) (J : Nat.Primes → B) (q : Nat.Primes) : ℝ :=
  Real.log (LocalArithmetic_1.rational_place_norm (some q) (j (J q))) - if ∃ k, LocalArithmetic_1.rational_place_norm (some q) (u (J q) k)
      ≠ 1 then Real.log
      (q : ℕ) else 0

theorem local_log_sum_formula {B τ : Type} (e : FinitePlace ℚ ≃ Nat.Primes)
    (he : ∀ w : FinitePlace ℚ, Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧ ∀ x : ℚ,
        w x = LocalArithmetic_1.rational_place_norm (some (e w)) x)
    (j : B → ℚ) (u : B → τ → ℚ) (I : B) (J : Nat.Primes → B) :
    w_arith.V.adelic_height j u (fun _ => I) (fun w => J (e w)) = Real.log |(j I : ℝ)| + ∑ᶠ q,
        prime_local_height j u J q := by
  classical
  unfold w_arith.V.adelic_height prime_local_height
  congr 1
  · simp [Rat.infinitePlace_apply]
  · rw [← finsum_comp_equiv e]
    refine finsum_congr fun w => ?_
    simp only [(he w).1, (he w).2]

open Classical in
def prime_support_1 (M : ℕ) (x : ℚ) : Finset ℕ :=
  (Finset.range (x.num.natAbs * x.den + 1)).filter fun q => q.Prime ∧ ¬ q ∣ M ∧ padicNorm q x ≠ 1

def rational_height_bound (M : ℕ) (x : ℚ) : ℕ := ∏ q ∈ prime_support_1 M x, q

theorem mem_exceptional_primes_imp {M : ℕ} {x : ℚ} {q : ℕ} (h : q ∈ prime_support_1 M x) :
    q.Prime ∧ ¬ q ∣ M ∧ padicNorm q x ≠ 1 := (Finset.mem_filter.1 h).2

theorem mem_exceptional_primes {M : ℕ} {x : ℚ} (hx : x ≠ 0) {q : ℕ} (hq : q.Prime) (hM : ¬ q ∣ M)
    (hn : padicNorm q x ≠ 1) : q ∈ prime_support_1 M x := by
  have := Fact.mk hq
  refine Finset.mem_filter.2 ⟨Finset.mem_range.2
      (Nat.lt_succ_of_le (Nat.le_of_dvd ?_ ?_)), hq, hM, hn⟩
  · exact Nat.mul_pos (Int.natAbs_pos.2 (Rat.num_ne_zero.2 hx)) x.den_pos
  · by_contra hd
    apply hn
    rw [hq.dvd_mul, not_or] at hd
    have h1 : padicNorm q (x.num : ℚ) = 1 :=
        (padicNorm.int_eq_one_iff _).2 (fun h => hd.1 (Int.natCast_dvd.1 h))
    have h2 : padicNorm q (x.den : ℚ) = 1 := (padicNorm.nat_eq_one_iff _).2 hd.2
    rw [← Rat.num_div_den x, padicNorm.div, h1, h2, div_one]

theorem rational_height_bound_pos (M : ℕ) (x : ℚ) : 0 < rational_height_bound M x :=
  Finset.prod_pos fun _ hq => (mem_exceptional_primes_imp hq).1.pos

theorem boundary_potential_mono_of_dvd {M : ℕ} {x : ℚ} {q : ℕ} (hq : q.Prime) (h : q ∣ rational_height_bound M x) :
    q ∈ prime_support_1 M x := by
  obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h
  rwa [(Nat.prime_dvd_prime_iff_eq hq (mem_exceptional_primes_imp hp).1).1 hqp]

theorem padic_norm_height_factor_eq_inv {M : ℕ} {x : ℚ} {q : ℕ} (h : q ∈ prime_support_1 M x) :
    padicNorm q (rational_height_bound M x : ℚ) = (q : ℚ)⁻¹ := by
  have hq := (mem_exceptional_primes_imp h).1
  have := Fact.mk hq
  have hnd : ¬ q ∣ ∏ p ∈ (prime_support_1 M x).erase q, p := by
    intro hd
    obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 hd
    exact Finset.ne_of_mem_erase hp ((Nat.prime_dvd_prime_iff_eq hq
      (mem_exceptional_primes_imp (Finset.mem_of_mem_erase hp)).1).1 hqp).symm
  rw [rational_height_bound, ← Finset.mul_prod_erase _ _ h, Nat.cast_mul, padicNorm.mul,
      padicNorm.padicNorm_p_of_prime,
    (padicNorm.nat_eq_one_iff _).2 hnd, mul_one]

theorem padic_norm_height_factor_le {M : ℕ} {x : ℚ} {q : ℕ} (hq : q.Prime) (t : ℤ) :
    padicNorm q ((t : ℚ) / rational_height_bound M x) ≤ if q ∣ M ∨ padicNorm q x = 1 then 1
        else (q : ℚ) := by
  have := Fact.mk hq
  have ht : padicNorm q (t : ℚ) ≤ 1 := padicNorm.of_int t
  rw [padicNorm.div]
  by_cases hS : q ∈ prime_support_1 M x
  · have h := mem_exceptional_primes_imp hS
    rw [padic_norm_height_factor_eq_inv hS, if_neg (by tauto), div_inv_eq_mul]
    calc padicNorm q (t : ℚ) * q ≤ 1 * q := by gcongr
      _ = q := one_mul _
  · have hnd : ¬ q ∣ rational_height_bound M x := fun h => hS (boundary_potential_mono_of_dvd hq h)
    rw [(padicNorm.nat_eq_one_iff _).2 hnd, div_one]
    split_ifs
    · exact ht
    · exact ht.trans (by exact_mod_cast hq.one_lt.le)

theorem padic_norm_le_inv_of_dvd {q P : ℕ} (hq : q.Prime) (h : q ∣ P) : padicNorm q (P : ℚ) ≤
    (q : ℚ)⁻¹ := by
  have := Fact.mk hq
  have := (padicNorm.dvd_iff_norm_le (p := q) (n := 1) (z := (P : ℤ))).1
      (by simpa using Int.natCast_dvd_natCast.2 h)
  simpa using this

theorem exists_orthogonal_of_minors_zero {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) (h : ∀ I, row_100 μ I = 0) :
    ∃ v₀ : Fin s → ℚ, v₀ ≠ 0 ∧ ∀ φ, v₀ ⬝ᵥ μ φ = 0 := by
  classical
  have hlo_136 : Submodule.span ℚ (Set.range μ) ≠ ⊤ := by
    intro htop
    obtain ⟨t, polynomial_criterion_of_level_bounds, h_arg_12183, hli⟩ := exists_linearIndependent ℚ (Set.range μ)
    let b : Module.Basis t ℚ (Fin s → ℚ) :=
        Module.Basis.mk hli (by rw [Subtype.range_coe, h_arg_12183, htop])
    let e : Fin s ≃ t := (Pi.basisFun ℚ (Fin s)).indexEquiv b
    have hmem : ∀ k, ∃ φ, μ φ = ((e k : t) : Fin s → ℚ) := fun k => polynomial_criterion_of_level_bounds (e k).2
    choose I hI using hmem
    have h_linIndep_29 : LinearIndependent ℚ (Matrix.of fun a k => μ (I k) a).col := by
      have heq : (Matrix.of fun a k => μ (I k) a).col = fun k => ((e k : t) : Fin s → ℚ) := by
        ext k a
        simp [Matrix.col, hI]
      rw [heq]
      exact hli.comp e e.injective
    have hd := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 h_linIndep_29)
    exact hd.ne_zero (h I)
  obtain ⟨g, hg0, hg⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hlo_136)
  have key : ∀ x, (fun a => g fun j => if a = j then 1 else 0) ⬝ᵥ x = g x := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ g x]
    simp [dotProduct, mul_comm]
  refine ⟨fun a => g fun j => if a = j then 1 else 0, fun h0 => hg0
      (LinearMap.ext fun x => ?_), fun φ => ?_⟩
  · rw [← key x, h0, zero_dotProduct, LinearMap.zero_apply]
  · rw [key]
    exact LinearMap.mem_ker.1 (hg (Submodule.subset_span ⟨φ, rfl⟩))


theorem exists_bounded_column_pair {s : ℕ} {Φ : Type} (f : Φ → ℚ)
    (μ : Φ → Fin s → ℚ) (M ρ C : ℕ)
    (exists_bounded_column_map : (Fin s → ℚ) → Fin C) (h : ∀ I, row_100 μ I = 0) :
    ∃ v v', v ≠ v' ∧ exists_bounded_column_map v = exists_bounded_column_map v' ∧ (∀ φ, |v ⬝ᵥ μ φ| ≤ s * ρ ∧ |v' ⬝ᵥ μ φ| ≤ s * ρ) ∧
      rational_vector_condition M f μ (v - v') := by
  obtain ⟨v₀, hv₀, h_arg_11260⟩ := exists_orthogonal_of_minors_zero μ h
  obtain ⟨t, t', h_loc_16547, hcol⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (C + 1) => exists_bounded_column_map (((t : ℕ) : ℚ) • v₀)) (by simp)
  refine ⟨((t : ℕ) : ℚ) • v₀, ((t' : ℕ) : ℚ) • v₀, fun heq => h_loc_16547 (Fin.ext ?_), hcol, fun φ => ?_,
    fun φ q _ => ?_⟩
  · exact_mod_cast smul_left_injective ℚ hv₀ heq
  · simp only [smul_dotProduct, h_arg_11260, smul_zero, abs_zero, and_self]
    positivity
  · simp only [sub_dotProduct, smul_dotProduct, h_arg_11260, smul_zero, sub_self, padicNorm.zero]
    split_ifs <;> positivity


def selected_row_matrix {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) (I : Fin s → Φ) : Matrix (Fin s) (Fin s) ℚ :=
  Matrix.of fun a k => μ (I k) a

theorem det_selected_row_matrix {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) (I : Fin s → Φ) :
    (selected_row_matrix μ I).det = row_100 μ I := rfl

theorem inverse_selected_row_bound {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) {I₀ : Fin s → Φ} (hm : row_100 μ I₀ ≠ 0)
    (hmax : ∀ I, |row_100 μ I| ≤ |row_100 μ I₀|) (φ : Φ) (k : Fin s) :
    |((selected_row_matrix μ I₀)⁻¹ *ᵥ μ φ) k| ≤ 1 := by
  have hc : (selected_row_matrix μ I₀).updateCol k (μ φ) = selected_row_matrix μ (Function.update I₀ k φ) := by
    ext a k'
    by_cases hk : k' = k
    · subst hk
      simp [selected_row_matrix]
    · simp [selected_row_matrix, Matrix.updateCol_ne hk, Function.update_of_ne hk]
  have h1 : ((selected_row_matrix μ I₀)⁻¹ *ᵥ μ φ) k = row_100 μ (Function.update I₀ k φ) / row_100 μ I₀ := by
    rw [Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec,
        Pi.smul_apply, smul_eq_mul,
      Matrix.cramer_apply, hc, Ring.inverse_eq_inv, det_selected_row_matrix, det_selected_row_matrix,
          div_eq_inv_mul]
  rw [h1, abs_div]
  exact (div_le_one (abs_pos.2 hm)).2 (hmax _)

theorem inverse_selected_matrix_mul_row {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) {I₀ : Fin s → Φ}
    (hm : row_100 μ I₀ ≠ 0) (k : Fin s) :
    (selected_row_matrix μ I₀)⁻¹ *ᵥ μ (I₀ k) = Pi.single k 1 := by
  have h1 : μ (I₀ k) = selected_row_matrix μ I₀ *ᵥ Pi.single k 1 := by
    rw [Matrix.mulVec_single_one]
    ext a
    simp [selected_row_matrix, Matrix.col]
  rw [h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (selected_row_matrix μ I₀)
    (by rw [det_selected_row_matrix]; exact isUnit_iff_ne_zero.2 hm), Matrix.one_mulVec]

theorem normalized_minor_formula {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) (I₀ : Fin s → Φ) (r : Φ → ℚ)
    (J : Fin s → Φ) :
    row_100 (fun φ a => r φ * ((selected_row_matrix μ I₀)⁻¹ *ᵥ μ φ) a) J =
      (∏ k, r (J k)) * ((row_100 μ I₀)⁻¹ * row_100 μ J) := by
  have blo_104 : (Matrix.of fun a k => ((selected_row_matrix μ I₀)⁻¹ *ᵥ μ (J k)) a) =
      (selected_row_matrix μ I₀)⁻¹ * selected_row_matrix μ J := by
    ext a k
    simp [selected_row_matrix, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have h1 := Matrix.det_mul_row (fun k => r (J k))
      (Matrix.of fun a k => ((selected_row_matrix μ I₀)⁻¹ *ᵥ μ (J k)) a)
  simp only [Matrix.of_apply] at h1
  rw [row_100, h1, blo_104, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, det_selected_row_matrix,
    det_selected_row_matrix]


theorem minor_ratio_of_scaling (exists_bihomogeneous_coordinates : LocalArithmetic_1.is_surjective_mod_prime.AbsoluteValueExtensionLaws) {s : ℕ} {Φ : Type} (f : Φ → ℚ)
    (hf : ∀ φ, f φ ≠ 0)
    (μ ν : Φ → Fin s → ℚ) {M D : ℕ} (hM : 0 < M) (hD : 0 < D) (I₀ : Fin s → Φ) (hm : row_100 μ I₀ ≠ 0)
    (hν : ∀ J, row_100 ν J = (∏ k, ((rational_height_bound M (f (J k)) : ℚ) / D)) *
        ((row_100 μ I₀)⁻¹ * row_100 μ J))
    (J : Nat.Primes → Fin s → Φ) (blo_104 : ∀ q, row_100 ν (J q) ≠ 0) (h_loc_8265 : ∀ q, row_100 μ (J q) ≠ 0)
        (q : Nat.Primes) :
    Real.log (LocalArithmetic_1.rational_place_norm (some q) (row_100 ν (J q))) ≤
      prime_local_height (row_100 μ) (fun I k => f (I k)) J q + -Real.log
          (LocalArithmetic_1.rational_place_norm (some q) ((M : ℚ) * (D : ℚ) ^ s * row_100 μ I₀)) := by
  have hq : (q : ℕ).Prime := q.2
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have h_loc_24386 : (M : ℚ) * (D : ℚ) ^ s * row_100 μ I₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast hM.ne') (pow_ne_zero _ hD0)) hm
  have h_lt_117 : 0 < M * ∏ k, rational_height_bound M (f (J q k)) :=
    Nat.mul_pos hM (Finset.prod_pos fun k _ => rational_height_bound_pos _ _)
  have hP0 : ((M * ∏ k, rational_height_bound M (f (J q k)) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast h_lt_117.ne'
  have local_valuation_transfer_of_variable_family : row_100 ν (J q) * ((M : ℚ) * (D : ℚ) ^ s * row_100 μ I₀) =
      ((M * ∏ k, rational_height_bound M (f (J q k)) : ℕ) : ℚ) * row_100 μ (J q) := by
    rw [hν, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    field_simp
  have habs := congrArg (LocalArithmetic_1.rational_place_norm (some q)) local_valuation_transfer_of_variable_family
  rw [rational_place_norm_mul exists_bihomogeneous_coordinates (some q) (row_100 ν (J q)), rational_place_norm_mul exists_bihomogeneous_coordinates (some q) _ (row_100 μ (J q))] at habs
  have ha := rational_place_norm_pos_1 exists_bihomogeneous_coordinates (some q) (blo_104 q)
  have hx := rational_place_norm_pos_1 exists_bihomogeneous_coordinates (some q) h_loc_24386
  have hb := rational_place_norm_pos_1 exists_bihomogeneous_coordinates (some q) (h_loc_8265 q)
  have hp := rational_place_norm_pos_1 exists_bihomogeneous_coordinates (some q) hP0
  have exh_100 := congrArg Real.log habs
  rw [Real.log_mul ha.ne' hx.ne', Real.log_mul hp.ne' hb.ne'] at exh_100
  have h_le_110 : Real.log (LocalArithmetic_1.rational_place_norm (some q) ((M * ∏ k, rational_height_bound M (f (J q k)) : ℕ) :
      ℚ)) +
      Real.log (LocalArithmetic_1.rational_place_norm (some q) (row_100 μ (J q))) ≤ prime_local_height (row_100 μ)
          (fun I k => f (I k)) J q := by
    unfold prime_local_height
    split_ifs with hk
    · obtain ⟨k, hk⟩ := hk
      beta_reduce at hk
      have hdvd : (q : ℕ) ∣ M * ∏ k, rational_height_bound M (f (J q k)) := by
        by_cases h_loc_19743 : (q : ℕ) ∣ M
        · exact h_loc_19743.mul_right _
        · have hmem : (q : ℕ) ∈ prime_support_1 M (f (J q k)) :=
            mem_exceptional_primes (hf _) hq h_loc_19743 (fun h1 => hk (by rw [rational_place_norm_some, h1, Rat.cast_one]))
          have h1 : (q : ℕ) ∣ rational_height_bound M (f (J q k)) :=
              Finset.dvd_prod_of_mem (fun p : ℕ => p) hmem
          exact Dvd.dvd.mul_left
              (h1.trans (Finset.dvd_prod_of_mem (fun k => rational_height_bound M (f (J q k)))
            (Finset.mem_univ k))) _
      have h2 := padic_norm_le_inv_of_dvd hq hdvd
      have h3 : Real.log (LocalArithmetic_1.rational_place_norm (some q) ((M * ∏ k, rational_height_bound M (f (J q k)) : ℕ) :
          ℚ)) ≤
          -Real.log (q : ℕ) := by
        rw [← Real.log_inv]
        refine Real.log_le_log hp ?_
        rw [rational_place_norm_some]
        have h4 := (Rat.cast_le (K := ℝ)).2 h2
        rwa [Rat.cast_inv, Rat.cast_natCast] at h4
      linarith
    · have h3 : Real.log (LocalArithmetic_1.rational_place_norm (some q)
        ((M * ∏ k, rational_height_bound M (f (J q k)) : ℕ) : ℚ)) ≤ 0 := by
        refine Real.log_nonpos hp.le ?_
        rw [rational_place_norm_some]
        have := Fact.mk hq
        exact ((Rat.cast_le (K := ℝ)).2 (padicNorm.of_nat _)).trans_eq Rat.cast_one
      linarith
  linarith


theorem rational_place_minor_bound (exists_bihomogeneous_coordinates : LocalArithmetic_1.is_surjective_mod_prime.AbsoluteValueExtensionLaws) (e : FinitePlace ℚ ≃ Nat.Primes)
    (he : ∀ w : FinitePlace ℚ, Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧ ∀ x : ℚ,
        w x = LocalArithmetic_1.rational_place_norm (some (e w)) x)
    {s : ℕ} {Φ : Type} [Fintype Φ] (f : Φ → ℚ) (hf : ∀ φ, f φ ≠ 0) (μ ν : Φ → Fin s → ℚ)
        {M D : ℕ} (hM : 0 < M)
    (hD : 0 < D) (I₀ : Fin s → Φ) (hm : row_100 μ I₀ ≠ 0)
    (hν : ∀ J, row_100 ν J = (∏ k, ((rational_height_bound M (f (J k)) : ℚ) / D)) *
        ((row_100 μ I₀)⁻¹ * row_100 μ J))
    {V : ℝ} (hV : directional_valuation_estimate f μ V) (J : Nat.Primes → Fin s → Φ) (blo_104 : ∀ q, row_100 ν (J q) ≠ 0) :
    ∑ᶠ q, Real.log (LocalArithmetic_1.rational_place_norm (some q) (row_100 ν (J q))) ≤ V + Real.log M + Real.log ((D :
        ℝ) ^ s) := by
  have h_loc_8265 : ∀ q, row_100 μ (J q) ≠ 0 := fun q h0 => blo_104 q (by rw [hν, h0, mul_zero, mul_zero])
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have h_loc_24386 : (M : ℚ) * (D : ℚ) ^ s * row_100 μ I₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast hM.ne') (pow_ne_zero _ hD0)) hm
  have hframe := (local_log_sum_formula e he (row_100 μ) (fun I k => f (I k)) I₀ J).symm.trans_le
    (hV _ _ (fun _ => hm) fun w => h_loc_8265 (e w))
  have h_loc_14115 : (support fun q => prime_local_height (row_100 μ) (fun I k => f (I k)) J q).Finite := by
    have hind : ∀ k : Fin s, (support fun q : Nat.Primes =>
        Real.log (LocalArithmetic_1.rational_place_norm (some q) ((fun β : Fin s → Φ => f (β k)) (J q)))).Finite :=
      fun k => finite_support_log_place exists_bihomogeneous_coordinates (fun β => f (β k)) J
    refine ((finite_support_log_place exists_bihomogeneous_coordinates (row_100 μ) J).union (Set.finite_iUnion hind)).subset ?_
    intro q hq
    rw [mem_support] at hq
    by_contra hno
    simp only [Set.mem_union, Set.mem_iUnion, mem_support, not_or, not_exists, not_not] at hno
    have hk : ¬ ∃ k, LocalArithmetic_1.rational_place_norm (some q) (f (J q k)) ≠ 1 := by
      push_neg
      exact fun k => Real.eq_one_of_pos_of_log_eq_zero (rational_place_norm_pos_1 exists_bihomogeneous_coordinates _ (hf _)) (hno.2 k)
    exact hq (by simp only [prime_local_height, if_neg hk, hno.1, sub_zero])
  have h_loc_15275 : (support fun q : Nat.Primes => -Real.log
      (LocalArithmetic_1.rational_place_norm (some q) ((M : ℚ) * (D : ℚ) ^ s * row_100 μ I₀))).Finite :=
    (finite_support_log_rational_place_norm exists_bihomogeneous_coordinates h_loc_24386).subset fun q hq => by simpa [mem_support] using hq
  have h_le_3053 : Real.log |(((M : ℚ) * (D : ℚ) ^ s * row_100 μ I₀ : ℚ) : ℝ)| =
      Real.log M + Real.log ((D : ℝ) ^ s) + Real.log |(row_100 μ I₀ : ℝ)| := by
    have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    have hD' : (D : ℝ) ^ s ≠ 0 := pow_ne_zero _ (by exact_mod_cast hD.ne')
    have h1 : |(((M : ℚ) * (D : ℚ) ^ s * row_100 μ I₀ : ℚ) : ℝ)| = (M : ℝ) *
        (D : ℝ) ^ s * |(row_100 μ I₀ : ℝ)| := by
      push_cast
      rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast]
    rw [h1, Real.log_mul (mul_ne_zero hM' hD') (abs_ne_zero.2 (Rat.cast_ne_zero.2 hm)),
        Real.log_mul hM' hD']
  calc ∑ᶠ q, Real.log (LocalArithmetic_1.rational_place_norm (some q) (row_100 ν (J q)))
      ≤ ∑ᶠ q, (prime_local_height (row_100 μ) (fun I k => f (I k)) J q +
          -Real.log (LocalArithmetic_1.rational_place_norm (some q) ((M : ℚ) * (D : ℚ) ^ s * row_100 μ I₀))) := by
        refine finsum_le_finsum ?_ ?_ fun q => minor_ratio_of_scaling exists_bihomogeneous_coordinates f hf μ ν hM hD I₀ hm hν J blo_104 h_loc_8265 q
        · exact finite_support_log_place exists_bihomogeneous_coordinates (row_100 ν) J
        · exact (h_loc_14115.union h_loc_15275).subset (support_add _ _)
    _ = ∑ᶠ q, prime_local_height (row_100 μ) (fun I k => f (I k)) J q +
          ∑ᶠ q, -Real.log (LocalArithmetic_1.rational_place_norm (some q) ((M : ℚ) * (D : ℚ) ^ s * row_100 μ I₀)) := by
        apply finsum_add_distrib
        · exact h_loc_14115
        · exact h_loc_15275
    _ = ∑ᶠ q, prime_local_height (row_100 μ) (fun I k => f (I k)) J q +
          Real.log |(((M : ℚ) * (D : ℚ) ^ s * row_100 μ I₀ : ℚ) : ℝ)| := by
        rw [finsum_neg_distrib, sum_log_finite_places_1 exists_bihomogeneous_coordinates h_loc_24386, neg_neg]
    _ ≤ V + Real.log M + Real.log ((D : ℝ) ^ s) := by
        rw [h_le_3053]
        linarith

end ExplicitBounds_1.CountingFieldsBounds_1.intermediate_field_of_extension_laws

namespace ExplicitBounds_1.CountingFieldsBounds_1
open w_arith w_arith.V w_arith.V.AlgebraicSpecialization_1
open Matrix intermediate_field_of_extension_laws

theorem number_field_subfield_condition_5 : intermediate_field_of_extension_laws := by
  classical
  intro finite_place_sum_bound exists_bihomogeneous_coordinates dual s Φ _ f μ V M ρ C exists_bounded_column_map hf hM hV hC
  by_cases exists_weighted_homogeneous_monic_relation : ∀ I, row_100 μ I = 0
  · exact exists_bounded_column_pair f μ M ρ C exists_bounded_column_map exists_weighted_homogeneous_monic_relation
  push_neg at exists_weighted_homogeneous_monic_relation
  obtain ⟨I₁, hI₁⟩ := exists_weighted_homogeneous_monic_relation
  have : Nonempty (Fin s → Φ) := ⟨I₁⟩
  obtain ⟨I₀, hI₀⟩ := Finite.exists_max fun I : Fin s → Φ => |row_100 μ I|
  have hm : row_100 μ I₀ ≠ 0 := fun h0 =>
    hI₁ (abs_eq_zero.1 (le_antisymm (by simpa [h0] using hI₀ I₁) (abs_nonneg _)))
  obtain ⟨e, he⟩ := finite_place_sum_bound
  set D : ℕ := ∏ φ, rational_height_bound M (f φ) with hD
  have hlt_101 : 0 < D := Finset.prod_pos fun φ _ => rational_height_bound_pos _ _
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hlt_101.ne'
  set ν : Φ → Fin s → ℚ := fun φ a => (rational_height_bound M (f φ) : ℚ) / D *
      ((selected_row_matrix μ I₀)⁻¹ *ᵥ μ φ) a with hν
  have h_mem_876 : ∀ J, row_100 ν J = (∏ k, ((rational_height_bound M (f (J k)) : ℚ) / D)) *
      ((row_100 μ I₀)⁻¹ * row_100 μ J) :=
    fun J => normalized_minor_formula μ I₀ (fun φ => (rational_height_bound M (f φ) : ℚ) / D) J
  have hlo_136 : ∀ a, Pi.single a 1 ∈ Submodule.span ℤ (Set.range ν) := by
    intro a
    have hc0 : (rational_height_bound M (f (I₀ a)) : ℚ) ≠ 0 :=
        by exact_mod_cast (rational_height_bound_pos _ _).ne'
    have hdvd : rational_height_bound M (f (I₀ a)) ∣ D :=
      Finset.dvd_prod_of_mem (fun φ => rational_height_bound M (f φ)) (Finset.mem_univ _)
    have h1 : (Pi.single a 1 : Fin s → ℚ) =
        ((D / rational_height_bound M (f (I₀ a)) : ℕ) : ℤ) • ν (I₀ a) := by
      ext b
      simp only [hν, inverse_selected_matrix_mul_row μ hm, Pi.smul_apply, zsmul_eq_mul, Int.cast_natCast,
          Nat.cast_div hdvd hc0]
      rw [← mul_assoc, div_mul_div_comm, mul_comm (D : ℚ) _, div_self
          (mul_ne_zero hc0 hD0), one_mul]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I₀ a, rfl⟩)
  obtain ⟨C', cl, hC', nonvanishing_on_closed_ball_of_frequently⟩ := dual s Φ ν (V + Real.log M + Real.log ((D : ℝ) ^ s)) hlo_136
    fun J blo_104 => rational_place_minor_bound exists_bihomogeneous_coordinates e he f hf μ ν hM hlt_101 I₀ hm h_mem_876 hV J blo_104
  obtain ⟨w, hw⟩ : ∃ w : (Fin s → Fin (ρ * D)) → Fin s → ℚ, ∀ y k, w y k = ((y k : ℕ) : ℚ) / D :=
    ⟨_, fun _ _ => rfl⟩
  have h_loc_25155 : ∀ y φ, (w y ᵥ* (selected_row_matrix μ I₀)⁻¹) ⬝ᵥ μ φ = w y ⬝ᵥ ((selected_row_matrix μ I₀)⁻¹ *ᵥ μ φ) :=
    fun y φ => (Matrix.dotProduct_mulVec _ _ _).symm
  have hcard : Fintype.card (Fin C' × Fin C) < Fintype.card (Fin s → Fin (ρ * D)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have h_loc_9630 : (0 : ℝ) < (D : ℝ) ^ s := pow_pos (by exact_mod_cast hlt_101) s
    have hE : Real.exp (V + Real.log M + Real.log ((D : ℝ) ^ s)) = M * Real.exp V *
        (D : ℝ) ^ s := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hMr, Real.exp_log h_loc_9630]
      ring
    have h1 : (C' : ℝ) * C < ((ρ * D : ℕ) : ℝ) ^ s :=
      calc (C' : ℝ) * C ≤ Real.exp (V + Real.log M + Real.log ((D : ℝ) ^ s)) * C := by gcongr
        _ = (C * M * Real.exp V) * (D : ℝ) ^ s := by rw [hE]; ring
        _ < (ρ : ℝ) ^ s * (D : ℝ) ^ s := mul_lt_mul_of_pos_right hC h_loc_9630
        _ = ((ρ * D : ℕ) : ℝ) ^ s := by push_cast; ring
    exact_mod_cast h1
  obtain ⟨y, y', h_loc_7969, hF⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun y => (cl fun a => ((y a : ℕ) : ℤ), exists_bounded_column_map (w y ᵥ* (selected_row_matrix μ I₀)⁻¹))) hcard
  have h_loc_19099 : cl (fun a => ((y a : ℕ) : ℤ)) = cl fun a => ((y' a : ℕ) : ℤ) := congrArg Prod.fst hF
  have h_loc_11338 : exists_bounded_column_map (w y ᵥ* (selected_row_matrix μ I₀)⁻¹) = exists_bounded_column_map (w y' ᵥ* (selected_row_matrix μ I₀)⁻¹) :=
    congrArg Prod.snd hF
  have homogeneous_component_eq_self_1 : ∀ y k, (w y ᵥ* (selected_row_matrix μ I₀)⁻¹) ⬝ᵥ μ (I₀ k) = w y k := by
    intro y k
    rw [h_loc_25155, inverse_selected_matrix_mul_row μ hm, dotProduct_single, mul_one]
  have noe_100 : ∀ y φ, |(w y ᵥ* (selected_row_matrix μ I₀)⁻¹) ⬝ᵥ μ φ| ≤ s * ρ := by
    intro y φ
    rw [h_loc_25155, dotProduct]
    calc |∑ k, w y k * ((selected_row_matrix μ I₀)⁻¹ *ᵥ μ φ) k| ≤ ∑ k, |w y k *
          ((selected_row_matrix μ I₀)⁻¹ *ᵥ μ φ) k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin s, (ρ : ℚ) := Finset.sum_le_sum fun k _ => by
          rw [abs_mul]
          have h1 : |w y k| ≤ ρ := by
            rw [hw, abs_of_nonneg (by positivity), div_le_iff₀ (by exact_mod_cast hlt_101)]
            exact_mod_cast (y k).isLt.le
          calc |w y k| * |((selected_row_matrix μ I₀)⁻¹ *ᵥ μ φ) k| ≤ ρ * 1 :=
                mul_le_mul h1 (inverse_selected_row_bound μ hm hI₀ φ k) (abs_nonneg _) (by positivity)
            _ = ρ := mul_one _
      _ = s * ρ := by simp
  refine ⟨w y ᵥ* (selected_row_matrix μ I₀)⁻¹, w y' ᵥ* (selected_row_matrix μ I₀)⁻¹,
    fun heq => h_loc_7969 (funext fun k => Fin.ext ?_), h_loc_11338, fun φ => ⟨noe_100 y φ, noe_100 y' φ⟩,
        fun φ q hq => ?_⟩
  · have h1 := congrArg (· ⬝ᵥ μ (I₀ k)) heq
    simp only [homogeneous_component_eq_self_1, hw] at h1
    exact_mod_cast (div_left_inj' hD0).1 h1
  · obtain ⟨t, ht⟩ := nonvanishing_on_closed_ball_of_frequently _ _ h_loc_19099 φ
    have hc0 : (rational_height_bound M (f φ) : ℚ) ≠ 0 := by exact_mod_cast (rational_height_bound_pos _ _).ne'
    have heq : (w y ᵥ* (selected_row_matrix μ I₀)⁻¹ - w y' ᵥ* (selected_row_matrix μ I₀)⁻¹) ⬝ᵥ μ φ =
        (t : ℚ) / rational_height_bound M (f φ) := by
      rw [eq_div_iff hc0, sub_dotProduct, h_loc_25155, h_loc_25155, ← ht]
      simp only [dotProduct, hν, hw]
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      push_cast
      ring
    rw [heq, Nat.cast_ite, Nat.cast_one]
    exact padic_norm_height_factor_le hq t

end ExplicitBounds_1.CountingFieldsBounds_1
