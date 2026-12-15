module
public import P.CurveOfInvariants_M50496

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.WeierstrassPlaces

open MvPolynomial Height Real Module NumberField

variable {K : Type} [Field K] {ι : Type}

private noncomputable def paired_exponent (D : ℕ) (m : ι →₀ ℕ) : Option ι →₀ ℕ :=
  m.mapDomain some + Finsupp.single none (D - m.degree)

private lemma paired_exponent_some_1 (D : ℕ) (m : ι →₀ ℕ) (i : ι) : paired_exponent D m (some i) = m i := by
  simp [paired_exponent, Finsupp.mapDomain_apply_of_injective (Option.some_injective ι) m i]

private lemma paired_exponent_injective (D : ℕ) : Function.Injective (paired_exponent (ι := ι) D) := by
  intro m m' h
  ext i
  rw [← paired_exponent_some_1 D m i, ← paired_exponent_some_1 D m' i, h]

private lemma paired_exponent_degree {D : ℕ} {m : ι →₀ ℕ} (hm : m.degree ≤ D) :
    (paired_exponent D m).degree = D := by
  simp only [paired_exponent, map_add, Finsupp.degree_mapDomain, Finsupp.degree_single]
  omega

private noncomputable def homogenized_polynomial_substitution (P : MvPolynomial ι ℤ) : MvPolynomial (Option ι) K :=
  ∑ m ∈ P.support, monomial (paired_exponent P.totalDegree m) (P.coeff m : K)

private lemma homogenization_degree (P : MvPolynomial ι ℤ) :
    (homogenized_polynomial_substitution (K := K) P).IsHomogeneous P.totalDegree :=
  IsHomogeneous.sum _ _ _ fun _ hm =>
    isHomogeneous_monomial _ (paired_exponent_degree (le_totalDegree hm))

private lemma paired_exponent_prod_at_one (D : ℕ) (m : ι →₀ ℕ) (α : ι → K) :
    (paired_exponent D m).prod (fun n e => (fun i : Option ι => i.elim 1 α) n ^ e) =
      m.prod fun i e => α i ^ e := by
  rw [paired_exponent, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp only [Finsupp.prod_single_index, Option.elim_none, Option.elim_some, one_pow, pow_zero, mul_one]

private lemma aeval_homogenization_at_one (P : MvPolynomial ι ℤ) (α : ι → K) :
    eval (fun i : Option ι => i.elim 1 α) (homogenized_polynomial_substitution P) = aeval α P := by
  rw [homogenized_polynomial_substitution, map_sum, aeval_def, eval₂_eq]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_monomial, paired_exponent_prod_at_one, Finsupp.prod]
  simp

private lemma polynomial_substitution_coeff (P : MvPolynomial ι ℤ) (m : ι →₀ ℕ) :
    (homogenized_polynomial_substitution (K := K) P).coeff (paired_exponent P.totalDegree m) = (P.coeff m : K) := by
  classical
  rw [homogenized_polynomial_substitution, coeff_sum]
  simp_rw [coeff_monomial, (paired_exponent_injective _).eq_iff]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, Int.cast_zero]

open scoped Classical in
private lemma polynomial_substitution_identity_3 (P : MvPolynomial ι ℤ) :
    (homogenized_polynomial_substitution (K := K) P).support ⊆ P.support.image (paired_exponent P.totalDegree) := by
  classical
  refine support_sum.trans (Finset.biUnion_subset.mpr fun m hm => ?_)
  exact (support_monomial_subset).trans (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ hm))

private lemma abs_int_cast_le (v : AbsoluteValue K ℝ) (n : ℤ) : v (n : K) ≤ |(n : ℝ)| := by
  have log_height_nat_cast_le_finrank_mul : ∀ k : ℕ, v (k : K) ≤ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      calc v ((k : K) + 1) ≤ v k + v 1 := v.add_le _ _
        _ ≤ k + 1 := by rw [map_one]; linarith
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · simpa using log_height_nat_cast_le_finrank_mul k
  · simpa [map_neg_eq_map] using log_height_nat_cast_le_finrank_mul k

open scoped Classical in
private lemma homogenization_coeff_1 (v : AbsoluteValue K ℝ) (P : MvPolynomial ι ℤ) :
    (AddMonoidAlgebra.coeff (homogenized_polynomial_substitution (K := K) P)).sum (fun _ c => v c) ≤
      ∑ m ∈ P.support, |(P.coeff m : ℝ)| := by
  classical
  calc (AddMonoidAlgebra.coeff (homogenized_polynomial_substitution (K := K) P)).sum (fun _ c => v c)
      = ∑ d ∈ (homogenized_polynomial_substitution (K := K) P).support, v ((homogenized_polynomial_substitution (K := K) P).coeff d) := rfl
    _ ≤ ∑ d ∈ P.support.image (paired_exponent P.totalDegree), v ((homogenized_polynomial_substitution (K := K) P).coeff d) :=
        Finset.sum_le_sum_of_subset_of_nonneg (polynomial_substitution_identity_3 P) fun _ _ _ => by positivity
    _ = ∑ m ∈ P.support, v ((P.coeff m : ℤ) : K) := by
        rw [Finset.sum_image fun a _ b _ h => paired_exponent_injective _ h]
        simp_rw [polynomial_substitution_coeff]
    _ ≤ ∑ m ∈ P.support, |(P.coeff m : ℝ)| := Finset.sum_le_sum fun m _ => abs_int_cast_le v _

private noncomputable def lifted_polynomial_pair (P : MvPolynomial ι ℤ) : Fin 2 → MvPolynomial (Option ι) K :=
  ![homogenized_polynomial_substitution P, X none ^ P.totalDegree]

private lemma homogeneous_coordinate_degree (P : MvPolynomial ι ℤ) (j : Fin 2) :
    (lifted_polynomial_pair (K := K) P j).IsHomogeneous P.totalDegree := by
  fin_cases j
  · exact homogenization_degree P
  · simpa [lifted_polynomial_pair] using (isHomogeneous_X K (none : Option ι)).pow P.totalDegree

private lemma aeval_homogeneous_coordinates (P : MvPolynomial ι ℤ) (α : ι → K) :
    (fun j => eval (fun i : Option ι => i.elim 1 α) (lifted_polynomial_pair P j)) = ![aeval α P, 1] := by
  ext j
  fin_cases j
  · simp [lifted_polynomial_pair, aeval_homogenization_at_one]
  · simp [lifted_polynomial_pair]

private lemma homogenization_support (P : MvPolynomial ι ℤ) {d : Option ι →₀ ℕ}
    (hd : d ∈ (homogenized_polynomial_substitution (K := K) P).support) : ∃ n : ℤ, (homogenized_polynomial_substitution (K := K) P).coeff d = n := by
  classical
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp (polynomial_substitution_identity_3 P hd)
  exact ⟨_, polynomial_substitution_coeff P m⟩

private lemma sum_valuation_coeff_X_pow (v : AbsoluteValue K ℝ) (i : Option ι) (D : ℕ) :
    (AddMonoidAlgebra.coeff (X i ^ D : MvPolynomial (Option ι) K)).sum (fun _ c => v c) = 1 := by
  classical
  change ∑ d ∈ (X i ^ D : MvPolynomial (Option ι) K).support, v ((X i ^ D : MvPolynomial (Option ι) K).coeff d) = 1
  rw [X_pow_eq_monomial, support_monomial, ite_eq_right one_ne_zero, Finset.sum_singleton, coeff_monomial,
    ite_eq_left rfl, map_one]

private lemma homogeneous_coordinate_support (P : MvPolynomial ι ℤ) (j : Fin 2) {d : Option ι →₀ ℕ}
    (hd : d ∈ (lifted_polynomial_pair (K := K) P j).support) : ∃ n : ℤ, (lifted_polynomial_pair (K := K) P j).coeff d = n := by
  classical
  fin_cases j
  · exact homogenization_support P hd
  · simp only [lifted_polynomial_pair, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hd ⊢
    rw [coeff_X_pow]
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩

variable [NumberField K]

private lemma homogeneous_coordinates_height_bound (P : MvPolynomial ι ℤ) (hS : 1 ≤ ∑ m ∈ P.support, |(P.coeff m : ℝ)|) :
    max (mulHeightBound (lifted_polynomial_pair (K := K) P)) 1 ≤ (∑ m ∈ P.support, |(P.coeff m : ℝ)|) ^ finrank ℚ K := by
  set S := ∑ m ∈ P.support, |(P.coeff m : ℝ)|
  have ten_101 : 1 ≤ S ^ finrank ℚ K := one_le_pow₀ hS
  refine max_le ?_ ten_101
  rw [mulHeightBound_eq]
  have hnon : (∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal (K := K),
      ⨆ j, max (⨆ s : (lifted_polynomial_pair (K := K) P j).support, v.val ((lifted_polynomial_pair (K := K) P j).coeff s)) 1) = 1 := by
    calc _ = ∏ᶠ _ : AdmissibleAbsValues.nonarchAbsVal (K := K), (1 : ℝ) := finprod_congr fun v => ?_
      _ = 1 := finprod_one
    have wed_100 := AdmissibleAbsValues.isNonarchimedean v.val v.prop
    refine le_antisymm (ciSup_le fun j => max_le (Real.iSup_le (fun s => ?_) zero_le_one) le_rfl) ?_
    · obtain ⟨n, hn⟩ := homogeneous_coordinate_support P j s.prop
      rw [hn]
      exact wed_100.apply_intCast_le_one (by simp) (map_one _) (map_neg_eq_map _) 
    · exact Finite.le_ciSup_of_le 0 (le_max_right _ _)
  have h_loc_1904 : (AdmissibleAbsValues.archAbsVal.map fun v : AbsoluteValue K ℝ =>
      ⨆ j, (AddMonoidAlgebra.coeff (lifted_polynomial_pair (K := K) P j)).sum (fun _ c => v c)).prod ≤ S ^ finrank ℚ K := by
    calc _ ≤ (AdmissibleAbsValues.archAbsVal.map fun _ : AbsoluteValue K ℝ => S).prod :=
          Multiset.prod_map_le_prod_map₀ _ _
            (fun v _ => Real.iSup_nonneg fun j => Finsupp.sum_nonneg' fun _ => by positivity)
            (fun v _ => ciSup_le fun j => ?_)
      _ = S ^ finrank ℚ K := by
          rw [Multiset.map_const', Multiset.prod_replicate, ← totalWeight_eq_finrank]
          rfl
    fin_cases j
    · exact homogenization_coeff_1 v P
    · simpa [lifted_polynomial_pair, sum_valuation_coeff_X_pow] using hS
  rw [hnon, mul_one]
  exact h_loc_1904

theorem number_field_polynomial_bound_8 : log_height_polynomial_eval_le := by
  intro K _ _ ι _ α P
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  have hS : 1 ≤ ∑ m ∈ P.support, |(P.coeff m : ℝ)| := by
    obtain ⟨m, hm⟩ := support_nonempty.mpr hP
    calc (1 : ℝ) ≤ |(P.coeff m : ℝ)| := by
          rw [← Int.cast_abs]
          exact_mod_cast Int.one_le_abs (MvPolynomial.mem_support_iff.mp hm)
      _ ≤ _ := Finset.single_le_sum (f := fun m => |(P.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hm
  have h := logHeight_eval_le (homogeneous_coordinate_degree (K := K) P) (fun i : Option ι => i.elim 1 α)
  rw [aeval_homogeneous_coordinates, ← logHeight₁_eq_logHeight] at h
  refine h.trans ?_
  gcongr
  calc Real.log (max (mulHeightBound (lifted_polynomial_pair (K := K) P)) 1)
      ≤ Real.log (_ ^ finrank ℚ K) :=
        Real.log_le_log (by positivity) (homogeneous_coordinates_height_bound P hS)
    _ = _ := Real.log_pow _ _

end Corollaries_1.zilber_pink_conjecture_1.WeierstrassPlaces
