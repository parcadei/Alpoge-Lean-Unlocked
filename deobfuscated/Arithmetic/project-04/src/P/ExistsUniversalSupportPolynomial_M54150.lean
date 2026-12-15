import Mathlib
import P.DifferentialGeneratingSystem_M24674

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

namespace residue_matrix_condition_6.E.IntegralMatrices_1

open MvPolynomial

theorem exists_ring_hom_extension {R S M : Type*} [CommRing R] [CommRing S] [IsDomain S] [Algebra R S]
    [Algebra.IsIntegral R S] [Field M] [IsAlgClosed M]
    (hinj : Function.Injective (algebraMap R S)) (φ : R →+* M) :
    ∃ ev : S →+* M, ∀ r, ev (algebraMap R S r) = φ r := by
  classical
  set p := RingHom.ker φ with hp
  haveI : p.IsPrime := RingHom.ker_isPrime φ
  obtain ⟨Q, -, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal S) (by
    intro r hr
    rw [Ideal.mem_comap, Ideal.mem_bot, ← map_zero (algebraMap R S)] at hr
    rw [hinj hr]; exact p.zero_mem)
  haveI := hQ
  haveI : Q.LiesOver p := ⟨hQp.symm⟩
  letI : Algebra (R ⧸ p) M := (RingHom.kerLift φ).toAlgebra
  haveI : FaithfulSMul (R ⧸ p) M :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective φ)
  haveI : Module.IsTorsionFree (R ⧸ p) M := FaithfulSMul.to_isTorsionFree _ _
  haveI : Module.IsTorsionFree (R ⧸ p) (S ⧸ Q) := FaithfulSMul.to_isTorsionFree _ _
  haveI : Algebra.IsAlgebraic (R ⧸ p) (S ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  let f : (S ⧸ Q) →ₐ[R ⧸ p] M := IsAlgClosed.lift
  refine ⟨f.toRingHom.comp (Ideal.Quotient.mk Q), fun r => ?_⟩
  have h1 : Ideal.Quotient.mk Q (algebraMap R S r) =
      algebraMap (R ⧸ p) (S ⧸ Q) (Ideal.Quotient.mk p r) :=
    rfl
  rw [RingHom.comp_apply, h1]
  change f (algebraMap (R ⧸ p) (S ⧸ Q) _) = _
  rw [AlgHom.commutes]
  exact RingHom.kerLift_mk φ r

theorem exists_root_lift {R Ω M : Type*} [CommRing R] [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]
    [Field M] (ev : integralClosure R Ω →+* M) (q : Polynomial (integralClosure R Ω))
    (hq : IsUnit q.leadingCoeff) (t : M) (ht : (q.map ev).eval t = 0) :
    ∃ r, q.eval r = 0 ∧ ev r = t := by
  classical
  set h_loc_22867 := q.map (algebraMap (integralClosure R Ω) Ω) with h_mem_1223
  have h_loc_18939 : h_loc_22867.Splits := IsAlgClosed.splits h_loc_22867
  obtain ⟨u, hu⟩ := hq
  have h_monic_17 : (Polynomial.C (↑u⁻¹ : integralClosure R Ω) * q).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, ← hu]
    exact u.inv_mul
  have hmem : ∀ r ∈ h_loc_22867.roots, r ∈ integralClosure R Ω := by
    intro r hr
    have hr0 : Polynomial.eval₂ (algebraMap (integralClosure R Ω) Ω) r (Polynomial.C (↑u⁻¹ : integralClosure R Ω) * q) = 0 := by
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
      have : Polynomial.eval₂ (algebraMap (integralClosure R Ω) Ω) r q = 0 := by
        rw [← Polynomial.eval_map]; exact (Polynomial.mem_roots'.1 hr).2
      rw [this, mul_zero]
    have hint : IsIntegral (integralClosure R Ω) r := ⟨_, h_monic_17, hr0⟩
    exact (mem_integralClosure_iff R Ω).2 (isIntegral_trans (R := R) r hint)
  let derivation_residue_set : Multiset (integralClosure R Ω) := h_loc_22867.roots.attach.map fun r => ⟨r.1, hmem r.1 r.2⟩
  have hrs : derivation_residue_set.map (algebraMap (integralClosure R Ω) Ω) = h_loc_22867.roots := by
    simp only [derivation_residue_set, Multiset.map_map]
    conv_rhs => rw [← Multiset.attach_map_val h_loc_22867.roots]
    rfl
  have hfac : q = Polynomial.C q.leadingCoeff * (derivation_residue_set.map fun s => Polynomial.X - Polynomial.C s).prod := by
    apply Polynomial.map_injective (algebraMap (integralClosure R Ω) Ω) Subtype.val_injective
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
    have hlc : algebraMap (integralClosure R Ω) Ω q.leadingCoeff = h_loc_22867.leadingCoeff := by
      rw [h_mem_1223, Polynomial.leadingCoeff_map_of_injective Subtype.val_injective]
    rw [hlc]
    conv_lhs => rw [← h_mem_1223, h_loc_18939.eq_prod_roots]
    congr 2
    rw [← hrs, Multiset.map_map]
    congr 1
    funext s
    simp
  have exi_115 : (q.map ev).eval t = ev q.leadingCoeff * (derivation_residue_set.map fun s => t - ev s).prod := by
    conv_lhs => rw [hfac]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl (fun s _ => by simp)
  rw [exi_115] at ht
  have eva_108 : ev q.leadingCoeff ≠ 0 := by
    rw [← hu]; exact (u.isUnit.map ev).ne_zero
  have height_bound_prod : (derivation_residue_set.map fun s => t - ev s).prod = 0 := (mul_eq_zero.1 ht).resolve_left eva_108
  obtain ⟨y, hy, hy0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 height_bound_prod)
  refine ⟨y, ?_, (sub_eq_zero.1 hy0).symm⟩
  have hyr : algebraMap (integralClosure R Ω) Ω y ∈ h_loc_22867.roots := by
    rw [← hrs]; exact Multiset.mem_map_of_mem _ hy
  have h2 := (Polynomial.mem_roots'.1 hyr).2
  rw [h_mem_1223, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_hom] at h2
  exact Subtype.val_injective (by simpa using h2)

section EquivariantThetaMap
variable {n : ℕ} {A : Type*} [CommRing A]

noncomputable def exists_universal_support_polynomial (j : Fin n) (g : Fin n → A) (m : MvPolynomial (Fin n) ℤ) : Polynomial A :=
  aeval (fun i => if i = j then Polynomial.X else Polynomial.C (g i)) m

theorem eval_support_polynomial {B : Type*} [CommRing B] (j : Fin n) (g : Fin n → A)
    (m : MvPolynomial (Fin n) ℤ) (ψ : A →+* B) (t : B) :
    ((exists_universal_support_polynomial j g m).map ψ).eval t = aeval (fun i => if i = j then t else ψ (g i)) m := by
  rw [Polynomial.eval_map, ← Polynomial.coe_eval₂RingHom]
  have key := DFunLike.congr_fun (MvPolynomial.comp_aeval
    (f := fun i => if i = j then Polynomial.X else Polynomial.C (g i))
    (Polynomial.eval₂RingHom ψ t).toIntAlgHom) m
  rw [AlgHom.comp_apply] at key
  change (Polynomial.eval₂RingHom ψ t).toIntAlgHom (exists_universal_support_polynomial j g m) = _
  unfold exists_universal_support_polynomial
  refine key.trans (congrArg (fun f => (aeval f) m) (funext fun i => ?_))
  split_ifs <;> simp

theorem specialization_eval_eq_aeval_update (j : Fin n) (g : Fin n → A) (m : MvPolynomial (Fin n) ℤ) (t : A) :
    (exists_universal_support_polynomial j g m).eval t = aeval (Function.update g j t) m := by
  have h := eval_support_polynomial j g m (RingHom.id A) t
  rw [Polynomial.map_id] at h
  rw [h]
  refine congrArg (fun f => (aeval f) m) (funext fun i => ?_)
  by_cases hi : i = j <;> simp [hi]

theorem specialized_monomial_eq_const_mul_pow (j : Fin n) (g : Fin n → A) (d : Fin n →₀ ℕ) :
    ∃ a : A, aeval (fun i => if i = j then Polynomial.X else Polynomial.C (g i))
      (monomial d (1 : ℤ)) = Polynomial.C a * Polynomial.X ^ (d j) := by
  refine Finsupp.induction d ⟨1, by simp⟩ ?_
  intro i k d _ _ ih
  obtain ⟨a, ha⟩ := ih
  rw [← one_mul (1 : ℤ), ← monomial_mul, map_mul, ha, aeval_monomial]
  by_cases hij : i = j
  · subst hij
    refine ⟨a, ?_⟩
    simp [pow_add]
    ring
  · refine ⟨g i ^ k * a, ?_⟩
    simp [hij, Finsupp.single_eq_of_ne, Ne.symm hij]
    ring

theorem exponent_eq_single_of_degree_bound (j : Fin n) (D : ℕ) (d : Fin n →₀ ℕ) (hj : D ≤ d j)
    (hs : (d.sum fun _ e => e) ≤ D) : d = Finsupp.single j D := by
  classical
  have hsum : (d.sum fun _ e => e) = ∑ i, d i := by
    rw [← Finsupp.degree_eq_sum]; rfl
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hs
  have h0 : ∑ i ∈ Finset.univ.erase j, d i = 0 := by omega
  rw [Finset.sum_eq_zero_iff] at h0
  ext i
  by_cases hi : i = j
  · subst hi; simp; omega
  · simp only [Finsupp.single_apply, Ne.symm hi, if_false]
    exact h0 i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)

theorem support_exponent_le_total_degree (j : Fin n) (m : MvPolynomial (Fin n) ℤ) (d : Fin n →₀ ℕ)
    (hd : d ∈ m.support) : d j ≤ m.totalDegree := by
  classical
  refine le_trans ?_ (le_totalDegree hd)
  have hsum : (d.sum fun _ e => e) = ∑ i, d i := by
    rw [← Finsupp.degree_eq_sum]; rfl
  rw [hsum]
  exact Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ j)

theorem support_polynomial_top_coeff (j : Fin n) (g : Fin n → A) (m : MvPolynomial (Fin n) ℤ) :
    (exists_universal_support_polynomial j g m).coeff m.totalDegree =
      ((m.coeff (Finsupp.single j m.totalDegree) : ℤ) : A) ∧
    ∀ k, m.totalDegree < k → (exists_universal_support_polynomial j g m).coeff k = 0 := by
  classical
  choose a ha using specialized_monomial_eq_const_mul_pow j g (A := A)
  have hsum : exists_universal_support_polynomial j g m = ∑ d ∈ m.support,
      (m.coeff d) • (Polynomial.C (a d) * Polynomial.X ^ (d j)) := by
    unfold exists_universal_support_polynomial
    conv_lhs => rw [m.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← ha d, ← map_zsmul, smul_monomial, smul_eq_mul, mul_one]
  have bounded_field_representation_one : a (Finsupp.single j m.totalDegree) = 1 := by
    have h := ha (Finsupp.single j m.totalDegree)
    rw [aeval_monomial, Finsupp.prod_single_index (by simp)] at h
    simp only [if_true, map_one, one_mul, Finsupp.single_eq_same] at h
    have h2 := congrArg (fun p => Polynomial.coeff p m.totalDegree) h
    simpa using h2.symm
  constructor
  · rw [hsum, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single (Finsupp.single j m.totalDegree)]
    · rw [Polynomial.coeff_smul, Polynomial.coeff_C_mul_X_pow, Finsupp.single_eq_same, if_pos rfl,
        bounded_field_representation_one, zsmul_eq_mul, mul_one]
    · intro d hd eva_108
      rw [Polynomial.coeff_smul, Polynomial.coeff_C_mul_X_pow]
      split_ifs with h
      · exact absurd (exponent_eq_single_of_degree_bound j _ d h.le (le_totalDegree hd)) eva_108
      · exact smul_zero _
    · intro h
      simp [MvPolynomial.notMem_support_iff.1 h]
  · intro k hk
    rw [hsum, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [Polynomial.coeff_smul, Polynomial.coeff_C_mul_X_pow, if_neg, smul_zero]
    have := support_exponent_le_total_degree j m d hd
    omega

end EquivariantThetaMap

section Integral

theorem aeval_eq_of_eq_on_vars {B : Type*} [CommRing B] (f g : Fin 10 → B) (p : MvPolynomial (Fin 10) ℤ)
    (h : ∀ i ∈ p.vars, f i = g i) : aeval f p = aeval g p := by
  rw [aeval_eq_eval₂Hom, aeval_eq_eval₂Hom]
  exact eval₂Hom_congr' rfl (fun i hi _ => h i hi) rfl

theorem map_aeval_int {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (g : Fin 10 → A)
    (p : MvPolynomial (Fin 10) ℤ) : φ (aeval g p) = aeval (fun i => φ (g i)) p := by
  have key := DFunLike.congr_fun (MvPolynomial.comp_aeval (f := g) φ.toIntAlgHom) p
  rw [AlgHom.comp_apply] at key
  exact key

theorem variable_index_lt {j i : Fin 10} {p : MvPolynomial (Fin 10) ℤ} (wed_100 : p.vars ⊆ residue_matrix_condition_6.E.rank_preserving_evaluation_bound j)
    (hi : i ∈ p.vars) (eva_108 : i ≠ j) : i.val < j.val := by
  have h := wed_100 hi
  simp only [residue_matrix_condition_6.E.rank_preserving_evaluation_bound, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact lt_of_le_of_ne (Fin.le_iff_val_le_val.1 h) (fun e => eva_108 (Fin.ext e))

theorem is_unit_int_cast_of_ne_zero {Q A : Type*} [CommRing Q] [Algebra ℚ Q] [CommRing A] [Algebra Q A]
    (c : ℤ) (hc : c ≠ 0) : IsUnit ((c : A)) := by
  have h : ((c : ℚ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 hc
  have e : (c : A) = algebraMap Q A (algebraMap ℚ Q (c : ℚ)) := by
    rw [map_intCast, map_intCast]
  rw [e]
  exact ((isUnit_iff_ne_zero.2 h).map _).map _

theorem variable_index_le_rank_bound {j i : Fin 10} {p : MvPolynomial (Fin 10) ℤ} (wed_100 : p.vars ⊆ residue_matrix_condition_6.E.rank_preserving_evaluation_bound j)
    (hi : i ∈ p.vars) : i.val ≤ j.val := by
  have h := wed_100 hi
  simp only [residue_matrix_condition_6.E.rank_preserving_evaluation_bound, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact Fin.le_iff_val_le_val.1 h

theorem specialization_preserves_degree_and_unit {A : Type*} [CommRing A] [Nontrivial A] (j : Fin 10) (g : Fin 10 → A)
    (m : MvPolynomial (Fin 10) ℤ) (hunit : ∀ c : ℤ, c ≠ 0 → IsUnit (c : A)) (hL : residue_matrix_condition_6.E.polynomial_variable_condition_1 j m) :
    (exists_universal_support_polynomial j g m).natDegree = m.totalDegree ∧ IsUnit (exists_universal_support_polynomial j g m).leadingCoeff := by
  obtain ⟨⟨-, hc⟩, -⟩ := hL
  obtain ⟨h_ne_zero_817, h_arg_6018⟩ := support_polynomial_top_coeff j g m
  have hu := hunit _ hc
  have log_height_nat_cast_le_finrank_mul : (exists_universal_support_polynomial j g m).natDegree = m.totalDegree :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.2 h_arg_6018) (h_ne_zero_817 ▸ hu.ne_zero)
  refine ⟨log_height_nat_cast_le_finrank_mul, ?_⟩
  rw [Polynomial.leadingCoeff, log_height_nat_cast_le_finrank_mul, h_ne_zero_817]
  exact hu

theorem universal_polynomial_degree_and_unit {A : Type*} [CommRing A] [Nontrivial A] [Algebra ℚ A] (j : Fin 10) (g : Fin 10 → A)
    (m : MvPolynomial (Fin 10) ℤ) (hL : residue_matrix_condition_6.E.polynomial_variable_condition_1 j m) :
    (exists_universal_support_polynomial j g m).natDegree = m.totalDegree ∧ IsUnit (exists_universal_support_polynomial j g m).leadingCoeff := by
  obtain ⟨⟨-, hc⟩, -⟩ := hL
  obtain ⟨h_ne_zero_817, h_arg_6018⟩ := support_polynomial_top_coeff j g m
  have hu : IsUnit ((m.coeff (Finsupp.single j m.totalDegree) : ℤ) : A) :=
    is_unit_int_cast_of_ne_zero (Q := ℚ) _ hc
  have log_height_nat_cast_le_finrank_mul : (exists_universal_support_polynomial j g m).natDegree = m.totalDegree :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.2 h_arg_6018) (h_ne_zero_817 ▸ hu.ne_zero)
  refine ⟨log_height_nat_cast_le_finrank_mul, ?_⟩
  rw [Polynomial.leadingCoeff, log_height_nat_cast_le_finrank_mul, h_ne_zero_817]
  exact hu

theorem integral_of_unit_leading_coeff {B A : Type*} [CommRing B] [CommRing A] [Algebra B A] (q : Polynomial B)
    (hq : IsUnit q.leadingCoeff) (x : A) (hx : (q.map (algebraMap B A)).eval x = 0) :
    IsIntegral B x := by
  obtain ⟨u, hu⟩ := hq
  have h_monic_17 : (Polynomial.C (↑u⁻¹ : B) * q).Monic :=
    Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; exact u.inv_mul)
  exact ⟨_, h_monic_17, by rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← Polynomial.eval_map, hx, mul_zero]⟩

theorem triangular_polynomial_system_vanishing {CyclotomicBaseField : Type*} [Field CyclotomicBaseField] [CharZero CyclotomicBaseField] (z : ℕ) (η : Fin 10 → CyclotomicBaseField)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (hL : ∀ j : Fin 10, z ≤ j.val → residue_matrix_condition_6.E.polynomial_variable_condition_1 j (m j))
    (h0 : ∀ j : Fin 10, z ≤ j.val → aeval η (m j) = 0) :
    ∀ i, IsIntegral (residue_matrix_condition_6.E.cyclotomic_parameter_algebra z η) (η i) := by
  classical
  suffices H : ∀ k : ℕ, ∀ i : Fin 10, i.val < k → IsIntegral (residue_matrix_condition_6.E.cyclotomic_parameter_algebra z η) (η i) from
    fun i => H _ i (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact ih i h
    by_cases hz : i.val < z
    · have hm : η i ∈ residue_matrix_condition_6.E.cyclotomic_parameter_algebra z η := Algebra.subset_adjoin ⟨i, hz, rfl⟩
      exact isIntegral_algebraMap (x := (⟨η i, hm⟩ : residue_matrix_condition_6.E.cyclotomic_parameter_algebra z η))
    · let A := integralClosure (residue_matrix_condition_6.E.cyclotomic_parameter_algebra z η) CyclotomicBaseField
      let g : Fin 10 → A := fun i' => if h' : i'.val < k then
        ⟨η i', (mem_integralClosure_iff _ CyclotomicBaseField).2 (ih i' h')⟩ else 0
      have h_loc_11844 := hL i (by omega)
      obtain ⟨-, hlc⟩ := universal_polynomial_degree_and_unit i g (m i) h_loc_11844
      have scaled_root_bound : ((exists_universal_support_polynomial i g (m i)).map (algebraMap A CyclotomicBaseField)).eval (η i) = 0 := by
        rw [eval_support_polynomial, ← h0 i (by omega)]
        apply aeval_eq_of_eq_on_vars
        intro i' hi'
        by_cases e : i' = i
        · simp [e]
        · have hlt : i'.val < k := h ▸ variable_index_lt h_loc_11844.1.1 hi' e
          simp [e, g, hlt]
      exact isIntegral_trans (R := residue_matrix_condition_6.E.cyclotomic_parameter_algebra z η) _ (integral_of_unit_leading_coeff _ hlc _ scaled_root_bound)

end Integral

section Degree

open IntermediateField in
theorem adjoin_top_of_triangular_relations {CyclotomicBaseField : Type*} [Field CyclotomicBaseField] [CharZero CyclotomicBaseField] (z δ : ℕ) (hδ : 1 ≤ δ)
    (η : Fin 10 → CyclotomicBaseField) (m : Fin 10 → MvPolynomial (Fin 10) ℤ)
    (htop : IntermediateField.adjoin ℚ (Set.range η) = ⊤)
    (hL : ∀ j : Fin 10, z ≤ j.val → residue_matrix_condition_6.E.polynomial_variable_condition_1 j (m j))
    (hD : ∀ j : Fin 10, z ≤ j.val → (m j).totalDegree ≤ δ)
    (h0 : ∀ j : Fin 10, z ≤ j.val → aeval η (m j) = 0) :
    FiniteDimensional (residue_matrix_condition_6.E.cyclotomic_coordinate_field z η) CyclotomicBaseField ∧ Module.finrank (residue_matrix_condition_6.E.cyclotomic_coordinate_field z η) CyclotomicBaseField ≤ δ ^ 10 := by
  classical
  let F : ℕ → IntermediateField ℚ CyclotomicBaseField := fun k => adjoin ℚ (η '' {i : Fin 10 | i.val < k})
  have hmono : ∀ a b, a ≤ b → F a ≤ F b := fun a b hab =>
    adjoin.mono ℚ _ _ (Set.image_mono fun i (hi : i.val < a) => (lt_of_lt_of_le hi hab : i.val < b))
  have hz : residue_matrix_condition_6.E.cyclotomic_coordinate_field z η = F z := rfl
  have step : ∀ k, z ≤ k → (hk : k < 10) →
      0 < relfinrank (F k) (F (k + 1)) ∧ relfinrank (F k) (F (k + 1)) ≤ δ := by
    intro k integral_linear_independence hk
    let j : Fin 10 := ⟨k, hk⟩
    have hle : F k ≤ adjoin ℚ (η '' {i : Fin 10 | i.val < k + 1}) := hmono k (k + 1) (Nat.le_succ k)
    have ring_hom_ext_of_surjective_mod : extendScalars hle = adjoin (F k) {η j} := by
      rw [extendScalars_adjoin]
      refine le_antisymm ?_ (adjoin.mono _ _ _ (Set.singleton_subset_iff.2 ⟨j, Nat.lt_succ_self k, rfl⟩))
      rw [adjoin_le_iff]
      rintro _ ⟨i, hi, rfl⟩
      by_cases e : i = j
      · rw [e]; exact subset_adjoin _ _ (Set.mem_singleton _)
      · have hik : i.val < k := by
          have : i.val ≠ k := fun h => e (Fin.ext h)
          simp only [Set.mem_ofPred_eq] at hi
          omega
        have hm : η i ∈ F k := subset_adjoin ℚ _ ⟨i, hik, rfl⟩
        exact (adjoin (F k) {η j}).algebraMap_mem (⟨η i, hm⟩ : F k)
    let g : Fin 10 → F k := fun i => if h : i.val < k then ⟨η i, subset_adjoin ℚ _ ⟨i, h, rfl⟩⟩ else 0
    have h_loc_4113 := hL j integral_linear_independence
    obtain ⟨log_height_nat_cast_le_finrank_mul, hlc⟩ := universal_polynomial_degree_and_unit j g (m j) h_loc_4113
    have scaled_root_bound : ((exists_universal_support_polynomial j g (m j)).map (algebraMap (F k) CyclotomicBaseField)).eval (η j) = 0 := by
      rw [eval_support_polynomial, ← h0 j integral_linear_independence]
      apply aeval_eq_of_eq_on_vars
      intro i' hi' 
      by_cases e : i' = j
      · simp [e]
      · have hlt : i'.val < k := variable_index_lt h_loc_4113.1.1 hi' e
        simp [e, g, hlt]
    have hint : IsIntegral (F k) (η j) := integral_of_unit_leading_coeff _ hlc _ scaled_root_bound
    have hpne : exists_universal_support_polynomial j g (m j) ≠ 0 := fun h => by
      rw [h, Polynomial.leadingCoeff_zero] at hlc; exact not_isUnit_zero hlc
    have hfr : relfinrank (F k) (F (k + 1)) = (minpoly (F k) (η j)).natDegree := by
      rw [relfinrank_eq_finrank_of_le hle, ring_hom_ext_of_surjective_mod, adjoin.finrank hint]
    rw [hfr]
    refine ⟨minpoly.natDegree_pos hint, ?_⟩
    have exists_weighted_homogeneous_monic_relation := minpoly.degree_le_of_ne_zero (F k) (η j) hpne (by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact scaled_root_bound)
    have := Polynomial.natDegree_le_natDegree exists_weighted_homogeneous_monic_relation
    rw [log_height_nat_cast_le_finrank_mul] at this
    exact this.trans (hD j integral_linear_independence)
  have hind : ∀ k, z ≤ k → k ≤ 10 →
      0 < relfinrank (F z) (F k) ∧ relfinrank (F z) (F k) ≤ δ ^ (k - z) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; rw [relfinrank_self]; simp
    | succ k integral_linear_independence ih =>
      intro h_loc_10401
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨h3, h4⟩ := step k integral_linear_independence (by omega)
      rw [← relfinrank_mul_relfinrank (hmono z k integral_linear_independence) (hmono k (k + 1) (Nat.le_succ k))]
      refine ⟨Nat.mul_pos h1 h3, ?_⟩
      rw [show k + 1 - z = (k - z) + 1 by omega, pow_succ]
      exact Nat.mul_le_mul h2 h4
  by_cases h_le_5012 : z ≤ 10
  · obtain ⟨h1, h2⟩ := hind 10 h_le_5012 le_rfl
    have h_loc_14120 : F 10 = ⊤ := by
      rw [← htop]
      show adjoin ℚ _ = adjoin ℚ _
      congr 1
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
      exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, i.isLt, h⟩⟩
    rw [h_loc_14120, relfinrank_top_right, ← hz] at h1 h2
    exact ⟨Module.finite_of_finrank_pos h1, h2.trans (Nat.pow_le_pow_right hδ (by omega))⟩
  · have log_height_le_of_size_bound : residue_matrix_condition_6.E.cyclotomic_coordinate_field z η = ⊤ := by
      rw [← htop]
      show adjoin ℚ _ = adjoin ℚ _
      congr 1
      ext x
      simp only [Set.mem_image, residue_matrix_condition_6.E.exceptional_indices, Set.mem_ofPred_eq, Set.mem_range]
      exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, by omega, h⟩⟩
    rw [log_height_le_of_size_bound]
    have h1 : Module.finrank (⊤ : IntermediateField ℚ CyclotomicBaseField) CyclotomicBaseField = 1 := IntermediateField.finrank_top
    exact ⟨Module.finite_of_finrank_pos (by rw [h1]; norm_num), by rw [h1]; exact Nat.one_le_pow _ _ hδ⟩

end Degree

section Construction

theorem integral_coordinates_specialization {R Ω M : Type*} [CommRing R] [Field Ω] [IsAlgClosed Ω] [Algebra R Ω] [Field M]
    (ev : integralClosure R Ω →+* M)
    (hunit : ∀ c : ℤ, c ≠ 0 → IsUnit ((c : integralClosure R Ω)))
    (z : ℕ) (base : Fin 10 → integralClosure R Ω) (h_loc_12104 : Fin 10 → M)
    (hbase : ∀ i : Fin 10, i.val < z → ev (base i) = h_loc_12104 i)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (hL : ∀ j : Fin 10, z ≤ j.val → residue_matrix_condition_6.E.polynomial_variable_condition_1 j (m j))
    (house_zero_2 : ∀ j : Fin 10, z ≤ j.val → aeval h_loc_12104 (m j) = 0) :
    ∃ η : Fin 10 → integralClosure R Ω, (∀ i : Fin 10, i.val < z → η i = base i) ∧
      (∀ i, ev (η i) = h_loc_12104 i) ∧ (∀ j : Fin 10, z ≤ j.val → aeval η (m j) = 0) := by
  classical
  suffices H : ∀ k, k ≤ 10 → ∃ η : Fin 10 → integralClosure R Ω,
      (∀ i : Fin 10, i.val < z → η i = base i) ∧ (∀ i : Fin 10, i.val < k → ev (η i) = h_loc_12104 i) ∧
      (∀ j : Fin 10, z ≤ j.val → j.val < k → aeval η (m j) = 0) by
    obtain ⟨η, h1, h2, h3⟩ := H 10 le_rfl
    exact ⟨η, h1, fun i => h2 i i.isLt, fun j hj => h3 j hj j.isLt⟩
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨base, fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk
    obtain ⟨η, h1, h2, h3⟩ := ih (by omega)
    let j : Fin 10 := ⟨k, by omega⟩
    by_cases h_loc_22265 : k < z
    · refine ⟨η, h1, fun i hi => ?_, fun j' hz hj' => h3 j' hz (by omega)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · exact h2 i h
      · rw [h1 i (by omega)]; exact hbase i (by omega)
    · have integral_linear_independence : z ≤ k := by omega
      have h_loc_4113 := hL j integral_linear_independence
      obtain ⟨-, hlc⟩ := specialization_preserves_degree_and_unit  j η (m j) hunit h_loc_4113
      have ht : ((exists_universal_support_polynomial j η (m j)).map ev).eval (h_loc_12104 j) = 0 := by
        rw [eval_support_polynomial, ← house_zero_2    j integral_linear_independence]
        apply aeval_eq_of_eq_on_vars
        intro i hi
        by_cases e : i = j
        · simp [e]
        · have hlt : i.val < k    := variable_index_lt h_loc_4113.1.1 hi e
          simp [e, h2 i hlt]
      obtain ⟨r, hr, exi_115⟩ := exists_root_lift ev _ hlc _ ht
      refine ⟨Function.update     η j r, fun i hi => ?_, fun i hi => ?_, fun j' hz hj' => ?_⟩
      · have eva_108 : i ≠ j := fun e => h_loc_22265 (by rw [e] at hi; exact hi)
        rw [Function.update_of_ne eva_108]; exact h1 i hi
      · by_cases e : i = j
        · rw [e, Function.update_self]; exact exi_115
        · rw [Function.update_of_ne e]
          have : i.val ≠ k :=     fun h => e (Fin.ext h)
          exact h2 i (by omega)
      · by_cases e : j' = j
        · rw [e, ← specialization_eval_eq_aeval_update];      exact hr
        · have h_lt_928 : j'.val < k := by
            have : j'.val ≠ k     := fun h => e (Fin.ext h)
            omega
          rw [aeval_eq_of_eq_on_vars             (Function.update η j r) η (m j') (fun i hi => Function.update_of_ne
            (fun e' => by
              have := variable_index_le_rank_bound     (hL j' hz).1.1 hi
              rw [e'] at this
              exact absurd this   (by simp [j]; omega)) _ _)]
          exact h3 j' hz h_lt_928

end Construction

section analytic_image_condition_3

theorem lifted_generators_adjoin_top {Ω : Type*} [Field Ω] [Algebra ℚ Ω] {ι : Type*} (f : ι → Ω) :
    IntermediateField.adjoin ℚ (Set.range (fun i => (⟨f i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ :
      IntermediateField.adjoin ℚ (Set.range f)))) = ⊤ := by
  set E := IntermediateField.adjoin ℚ (Set.range f)
  set T := IntermediateField.adjoin ℚ (Set.range (fun i => (⟨f i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : E)))
  have hle : E ≤ T.map (algebraMap E Ω).toRatAlgHom := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨f i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩,
      IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩, rfl⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, hy, hyx⟩ := hle x.2
  have : y = x := Subtype.val_injective hyx
  rw [← this]; exact hy

theorem coordinate_polynomial_condition_3 : residue_matrix_condition_6.E.exists_char_zero_realization_1 := by
  intro F _ _ x z δ ξ lam mu m hδ hS
  classical
  obtain ⟨-, -, -, h_loc_1905, hm0⟩ := hS
  let σ := {i : Fin 10 // i.val < z}
  let local_pair_relation := MvPolynomial σ ℚ
  let Ω := AlgebraicClosure (FractionRing local_pair_relation)
  let ControlledFiberMap := AlgebraicClosure F
  let S := integralClosure local_pair_relation Ω
  have h_inj_13 : Function.Injective (algebraMap local_pair_relation Ω) := by
    rw [IsScalarTower.algebraMap_eq local_pair_relation (FractionRing local_pair_relation) Ω]
    exact (algebraMap (FractionRing local_pair_relation) Ω).injective.comp (IsFractionRing.injective local_pair_relation (FractionRing local_pair_relation))
  have hinj : Function.Injective (algebraMap local_pair_relation S) := fun a b h => h_inj_13 (congrArg Subtype.val h)
  let base_change_morphism : local_pair_relation →+* ControlledFiberMap := (MvPolynomial.aeval (fun i : σ => algebraMap F ControlledFiberMap (ξ i.1))).toRingHom
  obtain ⟨ev, exi_115⟩ := exists_ring_hom_extension hinj base_change_morphism
  let base : Fin 10 → S := fun i => if h : i.val < z then algebraMap local_pair_relation S (X ⟨i, h⟩) else 0
  have hunit : ∀ c : ℤ, c ≠ 0 → IsUnit (c : S) := fun c hc => by
    have := (is_unit_int_cast_of_ne_zero (Q := ℚ) (A := local_pair_relation) c hc).map (algebraMap local_pair_relation S)
    rwa [map_intCast] at this
  have hbase : ∀ i : Fin 10, i.val < z → ev (base i) = algebraMap F ControlledFiberMap (ξ i) := by
    intro i hi
    simp only [base, dif_pos hi, exi_115, base_change_morphism, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact MvPolynomial.aeval_X (R := ℚ) _ _
  have house_zero_2 : ∀ j : Fin 10, z ≤ j.val → aeval (fun i => algebraMap F ControlledFiberMap (ξ i)) (m j) = 0 := by
    intro j hj
    have h := map_aeval_int (algebraMap F ControlledFiberMap) ξ (m j)
    rw [(hm0 j hj).1, map_zero] at h
    exact h.symm
  obtain ⟨η, h_le_3447, h_loc_13417, h_lt_468⟩ := integral_coordinates_specialization ev hunit z base _ hbase m (fun j hj => (h_loc_1905 j hj).1) house_zero_2
  let h_loc_5313 : Fin 10 → Ω := fun i => (η i : Ω)
  let E := IntermediateField.adjoin ℚ (Set.range h_loc_5313)
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  let η' : Fin 10 → E := fun i => ⟨h_loc_5313 i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  refine ⟨E, inferInstance, inferInstance, η', ?_⟩
  have hm' : ∀ j : Fin 10, z ≤ j.val → aeval η' (m j) = 0 := by
    intro j hj
    apply (algebraMap E Ω).injective
    rw [map_aeval_int, map_zero]
    have h2 := map_aeval_int (algebraMap S Ω) η (m j)
    rw [h_lt_468 j hj, map_zero] at h2
    exact h2.symm
  have htop : IntermediateField.adjoin ℚ (Set.range η') = ⊤ := lifted_generators_adjoin_top h_loc_5313
  have hind : AlgebraicIndependent ℚ (fun i : {i : Fin 10 // i.val < z} => η' i.1) := by
    apply AlgebraicIndependent.of_comp (algebraMap E Ω).toRatAlgHom
    have e : ((algebraMap E Ω).toRatAlgHom ∘ fun i : σ => η' i.1) = (algebraMap local_pair_relation Ω).toRatAlgHom ∘ MvPolynomial.X := by
      funext i
      simp only [Function.comp_apply, η', h_loc_5313, h_le_3447 i.1 i.2, base, dif_pos i.2]
      rfl
    rw [e]
    exact (MvPolynomial.algebraicIndependent_X σ ℚ).map' h_inj_13
  obtain ⟨hfin, hrank⟩ := adjoin_top_of_triangular_relations z δ (by omega) η' m htop (fun j hj => (h_loc_1905 j hj).1)
    (fun j hj => (h_loc_1905 j hj).2.1) hm'
  refine ⟨htop, hind, triangular_polynomial_system_vanishing z η' m (fun j hj => (h_loc_1905 j hj).1) hm', hm', hfin, hrank, ?_⟩
  intro G hG
  let ψ : MvPolynomial (Fin 10) ℚ →+* S := eval₂Hom ((algebraMap local_pair_relation S).comp MvPolynomial.C) η
  have h1 : (algebraMap S Ω).comp ψ = (algebraMap E Ω).comp (aeval η').toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (Subsingleton.elim (((algebraMap S Ω).comp ψ).comp C)
        (((algebraMap E Ω).comp (aeval η').toRingHom).comp C)) r
    · intro i
      simp [ψ, η', h_loc_5313]
  have h2 : ev.comp ψ = (algebraMap F ControlledFiberMap).comp (aeval ξ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (Subsingleton.elim ((ev.comp ψ).comp C)
        (((algebraMap F ControlledFiberMap).comp (aeval ξ).toRingHom).comp C)) r
    · intro i
      simp [ψ, h_loc_13417]
  have hψ : ψ G = 0 := by
    apply (Subtype.val_injective : Function.Injective (algebraMap S Ω))
    have := RingHom.congr_fun h1 G
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    change algebraMap S Ω (ψ G) = algebraMap S Ω 0
    rw [this, hG, map_zero, map_zero]
  have := RingHom.congr_fun h2 G
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hψ, map_zero] at this
  exact (algebraMap F ControlledFiberMap).injective (by rw [← this, map_zero])

end analytic_image_condition_3

section valuation_tower_compatibility_4

variable {CyclotomicBaseField : Type*} [Field CyclotomicBaseField] [CharZero CyclotomicBaseField]

omit [CharZero CyclotomicBaseField] in
theorem aeval_coordinate_substitution_2 (η : Fin 10 → CyclotomicBaseField) (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    aeval η (residue_matrix_condition_6.E.triangular_coordinate_shear j c i) = if i < j then η i - (c i : CyclotomicBaseField) * η j else η i := by
  unfold residue_matrix_condition_6.E.triangular_coordinate_shear
  split_ifs <;> simp

omit [CharZero CyclotomicBaseField] in
theorem coordinate_evaluation_eq_original (η : Fin 10 → CyclotomicBaseField) (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    aeval (fun k => aeval η (residue_matrix_condition_6.E.triangular_coordinate_shear j c k)) (residue_matrix_condition_6.E.finite_polynomial_system_estimate j c i) = η i := by
  unfold residue_matrix_condition_6.E.finite_polynomial_system_estimate
  split_ifs with h
  · simp only [map_add, map_mul, aeval_X, aeval_C, aeval_coordinate_substitution_2, if_pos h, lt_irrefl, if_false]
    simp
  · simp [aeval_coordinate_substitution_2, h]

theorem coordinate_substitution_preserves_algebra (z : ℕ) (η : Fin 10 → CyclotomicBaseField) (j : Fin 10) (c : Fin 10 → ℕ) (hj : j.val < z) :
    residue_matrix_condition_6.E.cyclotomic_parameter_algebra z (fun i => aeval η (residue_matrix_condition_6.E.triangular_coordinate_shear j c i)) = residue_matrix_condition_6.E.cyclotomic_parameter_algebra z η := by
  have hjm : η j ∈ residue_matrix_condition_6.E.cyclotomic_parameter_algebra z η := Algebra.subset_adjoin ⟨j, hj, rfl⟩
  apply le_antisymm
  · rw [residue_matrix_condition_6.E.cyclotomic_parameter_algebra, Algebra.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    have has_fderiv_at_im_of_has_deriv_at : η i ∈ residue_matrix_condition_6.E.cyclotomic_parameter_algebra z η := Algebra.subset_adjoin ⟨i, hi, rfl⟩
    simp only [aeval_coordinate_substitution_2]
    split_ifs
    · exact sub_mem has_fderiv_at_im_of_has_deriv_at (mul_mem (natCast_mem _ _) hjm)
    · exact has_fderiv_at_im_of_has_deriv_at
  · rw [residue_matrix_condition_6.E.cyclotomic_parameter_algebra, Algebra.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    set η' := fun i => aeval η (residue_matrix_condition_6.E.triangular_coordinate_shear j c i)
    have h' : ∀ k : Fin 10, k.val < z → η' k ∈ residue_matrix_condition_6.E.cyclotomic_parameter_algebra z η' := fun k hk =>
      Algebra.subset_adjoin ⟨k, hk, rfl⟩
    have e : η i = if i < j then η' i + (c i : CyclotomicBaseField) * η' j else η' i := by
      simp only [η', aeval_coordinate_substitution_2, lt_irrefl, if_false]
      split_ifs <;> ring
    show η i ∈ residue_matrix_condition_6.E.cyclotomic_parameter_algebra z η'
    rw [e]
    split_ifs
    · exact add_mem (h' i hi) (mul_mem (natCast_mem _ _) (h' j hj))
    · exact h' i hi

theorem cyclotomic_coordinate_field_eq (z : ℕ) (η : Fin 10 → CyclotomicBaseField) (j : Fin 10) (c : Fin 10 → ℕ) (hj : j.val < z) :
    residue_matrix_condition_6.E.cyclotomic_coordinate_field z (fun i => aeval η (residue_matrix_condition_6.E.triangular_coordinate_shear j c i)) = residue_matrix_condition_6.E.cyclotomic_coordinate_field z η := by
  have hjm : η j ∈ residue_matrix_condition_6.E.cyclotomic_coordinate_field z η := IntermediateField.subset_adjoin ℚ _ ⟨j, hj, rfl⟩
  apply le_antisymm
  · rw [residue_matrix_condition_6.E.cyclotomic_coordinate_field, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    have has_fderiv_at_im_of_has_deriv_at : η i ∈ residue_matrix_condition_6.E.cyclotomic_coordinate_field z η := IntermediateField.subset_adjoin ℚ _ ⟨i, hi, rfl⟩
    simp only [aeval_coordinate_substitution_2]
    split_ifs
    · exact sub_mem has_fderiv_at_im_of_has_deriv_at (mul_mem (natCast_mem _ _) hjm)
    · exact has_fderiv_at_im_of_has_deriv_at
  · rw [residue_matrix_condition_6.E.cyclotomic_coordinate_field, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    set η' := fun i => aeval η (residue_matrix_condition_6.E.triangular_coordinate_shear j c i)
    have h' : ∀ k : Fin 10, k.val < z → η' k ∈ residue_matrix_condition_6.E.cyclotomic_coordinate_field z η' := fun k hk =>
      IntermediateField.subset_adjoin ℚ _ ⟨k, hk, rfl⟩
    have e : η i = if i < j then η' i + (c i : CyclotomicBaseField) * η' j else η' i := by
      simp only [η', aeval_coordinate_substitution_2, lt_irrefl, if_false]
      split_ifs <;> ring
    show η i ∈ residue_matrix_condition_6.E.cyclotomic_coordinate_field z η'
    rw [e]
    split_ifs
    · exact add_mem (h' i hi) (mul_mem (natCast_mem _ _) (h' j hj))
    · exact h' i hi

noncomputable def weighted_variable_substitution (j : Fin 10) (c : Fin 10 → ℕ) : Fin 10 → MvPolynomial (Fin 10) ℚ :=
  fun i => if i < j then X i - C (c i : ℚ) * X j else X i

theorem aeval_coordinate_substitution {F : Type*} [Field F] [CharZero F] (ξ : Fin 10 → F) (j : Fin 10)
    (c : Fin 10 → ℕ) (i : Fin 10) :
    aeval ξ (weighted_variable_substitution j c i) = aeval ξ (residue_matrix_condition_6.E.triangular_coordinate_shear j c i) := by
  rw [aeval_coordinate_substitution_2]
  unfold weighted_variable_substitution
  split_ifs <;> simp

end valuation_tower_compatibility_4

section cyclotomic_coordinates_under_substitution

theorem initial_coordinate_substitution (F : Type) [Field F] [CharZero F] (CyclotomicBaseField : Type) [Field CyclotomicBaseField] [CharZero CyclotomicBaseField] (z δ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → CyclotomicBaseField)
    (j : Fin 10) (c : Fin 10 → ℕ) (hj : j.val < z) (hG : residue_matrix_condition_6.E.cyclotomic_coordinate_condition z δ ξ m η) :
    residue_matrix_condition_6.E.cyclotomic_coordinate_condition z δ (fun i => aeval ξ (residue_matrix_condition_6.E.triangular_coordinate_shear j c i)) (fun i => bind₁ (residue_matrix_condition_6.E.finite_polynomial_system_estimate j c) (m i))
      (fun i => aeval η (residue_matrix_condition_6.E.triangular_coordinate_shear j c i)) := by
  classical
  obtain ⟨htop, hind, hint, hm, hfin, hrank, hspec⟩ := hG
  set η' : Fin 10 → CyclotomicBaseField := fun i => aeval η (residue_matrix_condition_6.E.triangular_coordinate_shear j c i) with complex_coordinates
  have hlo_120 : ∀ i, aeval (fun k => η' k) (residue_matrix_condition_6.E.finite_polynomial_system_estimate j c i) = η i :=
    coordinate_evaluation_eq_original η j c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [← hlo_120 i]
    have hmem : ∀ k, η' k ∈ IntermediateField.adjoin ℚ (Set.range η') := fun k =>
      IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩
    unfold residue_matrix_condition_6.E.finite_polynomial_system_estimate
    split_ifs
    · simp only [map_add, map_mul, aeval_X, aeval_C]
      exact add_mem (hmem i) (mul_mem (by simp) (hmem j))
    · simp only [aeval_X]; exact hmem i
  ·
    let σ := {i : Fin 10 // i.val < z}
    let h_loc_6749 : σ := ⟨j, hj⟩
    let τ : σ → MvPolynomial σ ℚ := fun i => if i.1 < j then X i + C (c i.1 : ℚ) * X h_loc_6749 else X i
    let τ' : σ → MvPolynomial σ ℚ := fun i => if i.1 < j then X i - C (c i.1 : ℚ) * X h_loc_6749 else X i
    have h_le_4907 : (bind₁ τ).comp (bind₁ τ') = AlgHom.id ℚ _ := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, bind₁_X_right, AlgHom.id_apply, τ']
      split_ifs with h
      · simp [τ, h_loc_6749, h]
      · simp [τ, h]
    have hτ : ∀ p, bind₁ τ (bind₁ τ' p) = p := fun p => DFunLike.congr_fun h_le_4907 p
    rw [algebraicIndependent_iff_injective_aeval] at hind ⊢
    intro p q hpq
    have e : ∀ r : MvPolynomial σ ℚ, aeval (fun i : σ => η' i.1) r = aeval (fun i : σ => η i.1) (bind₁ τ' r) := by
      intro r
      rw [aeval_bind₁]
      refine congrArg (fun f => aeval f r) (funext fun i => ?_)
      simp only [τ', η', aeval_coordinate_substitution_2]
      split_ifs <;> simp [h_loc_6749]
    rw [e, e] at hpq
    have := hind hpq
    rw [← hτ p, ← hτ q, this]
  ·
    intro i
    rw [coordinate_substitution_preserves_algebra z η j c hj]
    simp only [η', aeval_coordinate_substitution_2]
    split_ifs
    · have hc : IsIntegral (residue_matrix_condition_6.E.cyclotomic_parameter_algebra z η) ((c i : ℕ) : CyclotomicBaseField) := by
        have := isIntegral_algebraMap (R := residue_matrix_condition_6.E.cyclotomic_parameter_algebra z η) (A := CyclotomicBaseField) (x := ((c i : ℕ) : residue_matrix_condition_6.E.cyclotomic_parameter_algebra z η))
        rwa [map_natCast] at this
      exact (hint i).sub (hc.mul (hint j))
    · exact hint i
  ·
    intro i hi
    rw [aeval_bind₁]
    have : (fun k => aeval η' (residue_matrix_condition_6.E.finite_polynomial_system_estimate j c k)) = η := funext hlo_120
    rw [this]; exact hm i hi
  · rw [cyclotomic_coordinate_field_eq z η j c hj]; exact hfin
  · rw [cyclotomic_coordinate_field_eq z η j c hj]; exact hrank
  · intro G hne_106
    have e1 : aeval η' G = aeval η (bind₁ (weighted_variable_substitution j c) G) := by
      rw [aeval_bind₁]
      exact congrArg (fun f => aeval f G) (funext fun i => (aeval_coordinate_substitution η j c i).symm)
    have e2 : aeval (fun i => aeval ξ (residue_matrix_condition_6.E.triangular_coordinate_shear j c i)) G = aeval ξ (bind₁ (weighted_variable_substitution j c) G) := by
      rw [aeval_bind₁]
      exact congrArg (fun f => aeval f G) (funext fun i => (aeval_coordinate_substitution ξ j c i).symm)
    rw [e2]; rw [e1] at hne_106; exact hspec _ hne_106

end cyclotomic_coordinates_under_substitution

end residue_matrix_condition_6.E.IntegralMatrices_1

namespace residue_matrix_condition_6.E

theorem modular_polynomial_evaluation : residue_matrix_condition_6.E.exists_char_zero_realization_1 := residue_matrix_condition_6.E.IntegralMatrices_1.coordinate_polynomial_condition_3

theorem modular_polynomial_reduction_1 : residue_matrix_condition_6.E.cyclotomic_coordinates_under_substitution := by
  intro F _ _ CyclotomicBaseField _ _ z δ ξ m η j c hj hG
  exact residue_matrix_condition_6.E.IntegralMatrices_1.initial_coordinate_substitution F CyclotomicBaseField z δ ξ m η j c hj hG

end residue_matrix_condition_6.E
