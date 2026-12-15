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
import P.ScaledBallMeanLeIntegral_M52004
import P.SkewPairingOfTendsto_M62452
import P.PrimeQuotientSubstitutionRelations_M39144
import P.AdmissibleSubobjectAction_M57335
import P.ReductionNeZeroOfEven_M89814

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Module Matrix ComplexArithmetic.K is_dependent_over_set int_106
noncomputable section
namespace finite_place_sum.K.DifferentialGeneratingSystem

def scaled_product_le {n : Type} (k : ℤ) : auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type n := LinearMap.prodMap .id ((k : ℚ) • .id)

theorem has_sum_congr_apply {α : Type} {f f' : α → ℂ} {a : ℂ} (h : HasSum f a) (e : ∀ b, f' b = f b) : HasSum f' a :=
  (funext e : f' = f) ▸ h

theorem has_sum_prod_pi {α : Type} {l : ℕ} {a : Fin l → α → ℂ} {s : Fin l → ℂ} (h : ∀ j, HasSum (a j) (s j)) :
    HasSum (fun f : Fin l → α => ∏ j, a j (f j)) (∏ j, s j) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have k := ih fun j => h j.succ
    rw [← (Fin.consEquiv fun _ => α).hasSum_iff, Fin.prod_univ_succ]
    have u := summable_mul_of_summable_norm (h 0).summable.norm k.summable.norm
    have := (h 0).mul k u
    refine has_sum_congr_apply this fun p => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]

theorem theta_product_expansion {g r : ℕ} (z : r ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Adj_101 Ω) (k : ℤ) (b : FiniteRelationWitnesses (Fin g) r) :
    HasSum (fun f : Fin g → ℤ => ex (k / r ^ 2) ^ (∑ i, (b.1 i + 2 * r * f i) * b.2 i : ℤ) *
      ex ((∑ i, ∑ i', ((r * f i + b.1 i) * (r * f i' + b.1 i') : ℤ) * Ω i i') / r ^ 2)) (EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing (scaled_product_le k (exists_coordinate_slice_degree_lt_three b)))) := by
  obtain ⟨c, c₀, hc⟩ := exists_pos_lower_bound_of_pos_def h.2
  have r₀ : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 z
  have s := Summable.of_norm_bounded (summable_lattice_exp_neg.mul_left _) fun l => theta_exponential_norm_le (Ω := Ω)
    (Y := Ω.map Complex.im) (half_pos c₀) (fun x => by rw [mul_div_cancel₀ _ two_ne_zero]; exact hc x)
    (fun i j => by simpa using (half_pos c₀).le) (z := eve_101 Ω (chain_of_injective_reindexing (scaled_product_le k (exists_coordinate_slice_degree_lt_three b))))
    (fun i => (Complex.abs_im_le_norm _).trans (norm_le_pi_norm _ i)) l
  refine has_sum_congr_apply (s.hasSum.mul_left (ex (complex_of_rooted_direction_system (chain_of_injective_reindexing (scaled_product_le k (exists_coordinate_slice_degree_lt_three b))).1 ⬝ᵥ eve_101 Ω (chain_of_injective_reindexing (scaled_product_le k (exists_coordinate_slice_degree_lt_three b)))))) fun f => ?_
  have p : ∀ (t : ℂ) (k : ℤ), ex t ^ k = ex (k * t) := fun t k => by
    rw [ex, ex, ← Complex.exp_int_mul, mul_left_comm]
  rw [p, ← ex_add, ← ex_add]
  congr 1
  have e₁ : complex_of_rooted_direction_system (chain_of_injective_reindexing (scaled_product_le k (exists_coordinate_slice_degree_lt_three b))).1 = (r : ℂ)⁻¹ • fun i => (b.1 i : ℂ) := funext fun i => by
    simp [complex_of_rooted_direction_system, chain_of_injective_reindexing, exists_coordinate_slice_degree_lt_three, scaled_product_le, div_eq_inv_mul, mul_assoc]
  have e₂ : complex_of_rooted_direction_system (chain_of_injective_reindexing (scaled_product_le k (exists_coordinate_slice_degree_lt_three b))).2 = (k * (r : ℂ)⁻¹) • fun i => (b.2 i : ℂ) := funext fun i => by
    simp [complex_of_rooted_direction_system, chain_of_injective_reindexing, exists_coordinate_slice_degree_lt_three, scaled_product_le, div_eq_inv_mul, mul_assoc]
  have e₃ : (∑ i, ∑ i', ((r * f i + b.1 i) * (r * f i' + b.1 i') : ℤ) * Ω i i') =
      ((r : ℂ) • (fun i => (f i : ℂ)) + fun i => (b.1 i : ℂ)) ⬝ᵥ Ω *ᵥ
        ((r : ℂ) • (fun i => (f i : ℂ)) + fun i => (b.1 i : ℂ)) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    push_cast
    ring
  have e₄ : ((∑ i, (b.1 i + 2 * r * f i) * b.2 i : ℤ) : ℂ) =
      ((fun i => (b.1 i : ℂ)) + (2 * r : ℂ) • fun i => (f i : ℂ)) ⬝ᵥ fun i => (b.2 i : ℂ) := by
    simp [dotProduct]
  rw [eve_101, e₁, e₂, e₃, e₄]
  generalize (fun i => (b.1 i : ℂ)) = u
  generalize (fun i => (b.2 i : ℂ)) = v
  generalize (fun i => (f i : ℂ)) = w
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    dot_mulvec_comm_of_symmetric h.1 u w, two_smul]
  field_simp
  ring

theorem theta_row_series {g r l : ℕ} (z : r ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Adj_101 Ω) (k : ℤ) (m : Fin l → FiniteRelationWitnesses (Fin g) r) :
    HasSum (fun M : Fin g → Fin g → ℤ => row m (ex (k / r ^ 2)) M * ex ((∑ i, ∑ i', M i i' * Ω i i') / r ^ 2))
      (∏ j, EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing (scaled_product_le k (exists_coordinate_slice_degree_lt_three (m j))))) := by
  refine has_sum_congr_apply ((has_sum_prod_pi fun j => theta_product_expansion z h k (m j)).tsum_fiberwise (sum_100 m)) fun M => ?_
  have e : sum_100 m ⁻¹' {M} = ↑{f ∈ Fintype.piFinset fun _ : Fin l => Fintype.piFinset fun _ : Fin g =>
      Finset.Icc (-∑ i, M i i) (∑ i, M i i) | sum_100 m f = M} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.coe_filter, Set.mem_ofPred_eq, iff_and_self,
      Fintype.mem_piFinset, Finset.mem_Icc, ← abs_le]
    rintro rfl j i
    have a : (r * f j i + (m j).1 i) * (r * f j i + (m j).1 i) ≤ ∑ i, sum_100 m f i i :=
      (Finset.single_le_sum (f := fun j => (r * f j i + (m j).1 i) * (r * f j i + (m j).1 i))
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => sum_100 m f i i)
        (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ i))
    refine le_trans ?_ ((Int.le_self_sq |r * f j i + (m j).1 i|).trans (by rwa [sq_abs, sq]))
    have c : (((m j).1 i : ℕ) : ℤ) < r := by exact_mod_cast ((m j).1 i).2
    have c' : (0 : ℤ) ≤ ((m j).1 i : ℕ) := by positivity
    rcases le_or_gt 0 (f j i) with d | d
    · rw [abs_of_nonneg d]
      refine le_trans ?_ (le_abs_self _)
      nlinarith
    · rw [abs_of_neg d]
      refine le_trans ?_ (neg_le_abs _)
      nlinarith
  have t : ∀ (F : (Fin l → Fin g → ℤ) → ℂ) {S : Set _} {T : Finset _},
      S = T → ∑' b : S, F b.1 = ∑ b ∈ T, F b := by
    rintro F _ T rfl
    exact T.tsum_subtype' F
  refine Eq.trans ?_ (t (fun f => ∏ j, (ex (k / r ^ 2) ^ (∑ i, ((m j).1 i + 2 * r * f j i) * (m j).2 i : ℤ) *
    ex ((∑ i, ∑ i', ((r * f j i + (m j).1 i) * (r * f j i' + (m j).1 i') : ℤ) * Ω i i') / r ^ 2))) e).symm
  rw [row, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f q => ?_
  rw [← (Finset.mem_filter.1 q).2, Finset.prod_mul_distrib, ← ex_sum, ← Finset.sum_div]
  congr 1
  · generalize (Finset.univ : Finset (Fin l)) = S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S n ih => rw [Finset.sum_insert n, Finset.prod_insert n, zpow_add₀ (ex_ne_zero_2 _), ih]
  · congr 2
    simp only [sum_100, Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin l)))]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem scaled_coordinate_quotient {g r : ℕ} (z : r ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Adj_101 Ω) (k : ℤ) (c : ℂ) (D : ℕ) :
    BlockNormalFormConditions (ex (k / r ^ 2)) D ⊤ fun b : FiniteRelationWitnesses (Fin g) r => EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing (scaled_product_le k (exists_coordinate_slice_degree_lt_three b))) / c := fun l _ x a => by
  have H : HasSum (fun M : Fin g → Fin g → ℤ => (∑ m, x m * row m (ex (k / r ^ 2)) M) *
      ex ((∑ i, ∑ i', M i i' * Ω i i') / r ^ 2)) (∑ m, x m * ∏ j, EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing (scaled_product_le k (exists_coordinate_slice_degree_lt_three (m j))))) := by
    simpa only [Finset.sum_mul, mul_assoc] using
      hasSum_sum (s := Finset.univ) fun m _ => (theta_row_series z h k m).mul_left (x m)
  have := H.unique (by simpa only [a _ le_top, zero_mul] using hasSum_zero)
  simp only [Finset.prod_div_distrib, ← mul_div_assoc, ← Finset.sum_div, this, zero_div]

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem exists_quadratic_slice_representative (z : r ≠ 0) {a : auxiliary_index_type (Fin g)} (h : r • a ∈ NondegenerateAdjointRepresentation _) :
    ∃ b : FiniteRelationWitnesses (Fin g) r, a - exists_coordinate_slice_degree_lt_three b ∈ NondegenerateAdjointRepresentation _ := by
  have := NeZero.mk z
  obtain ⟨l, e⟩ := IntegralPolynomials_4.mem_lattice_iff_int_pair.1 h
  obtain ⟨b, hb⟩ := AdjointGeneratingTriple.dist_le_of_rare_residue_error (m := r) l
  obtain ⟨l', e'⟩ := hb 0
  rw [show AdjointGeneratingTriple.up (0 : FiniteRelationWitnesses (Fin g) r) = 0 from rfl, zero_add, zero_add] at e'
  have tendsto_inv_pow_at_top_zero : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 z
  refine ⟨b, IntegralPolynomials_4.mem_lattice_iff_int_pair.2 ⟨l', Prod.ext (funext fun i => ?_) (funext fun i => ?_)⟩⟩
  · have := congrFun (congrArg Prod.fst e) i
    simp [e', AdjointGeneratingTriple.up] at this
    simp only [exists_coordinate_slice_degree_lt_three, Prod.fst_sub, Pi.sub_apply]
    field_simp
    linarith
  · have := congrFun (congrArg Prod.snd e) i
    simp [e', AdjointGeneratingTriple.up] at this
    simp only [exists_coordinate_slice_degree_lt_three, Prod.snd_sub, Pi.sub_apply]
    field_simp
    linarith

theorem smul_slice_mem_adjoint (z : r ≠ 0) (b : FiniteRelationWitnesses (Fin g) r) : r • exists_coordinate_slice_degree_lt_three b ∈ NondegenerateAdjointRepresentation _ := by
  have tendsto_inv_pow_at_top_zero : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 z
  refine IntegralPolynomials_4.mem_lattice_iff_int_pair.2 ⟨AdjointGeneratingTriple.up b, ?_⟩
  ext i <;> simp [exists_coordinate_slice_degree_lt_three, AdjointGeneratingTriple.up] <;> field_simp

theorem scaled_product_sub_mem_adjoint {k t : ℤ} {n : ℕ} (h : k = 1 + n * t) {a : auxiliary_index_type (Fin g)} (ha : n • a ∈ NondegenerateAdjointRepresentation _) :
    scaled_product_le k a - a ∈ NondegenerateAdjointRepresentation _ := by
  obtain ⟨l, e⟩ := IntegralPolynomials_4.mem_lattice_iff_int_pair.1 ha
  refine IntegralPolynomials_4.mem_lattice_iff_int_pair.2 ⟨(0, t • l.2), Prod.ext (funext fun i => by simp [scaled_product_le]) (funext fun i => ?_)⟩
  have := congrFun (congrArg Prod.snd e) i
  simp at this
  simp [scaled_product_le, h, ← this]
  ring

theorem scaled_product_mem_adjoint (k : ℤ) {a : auxiliary_index_type (Fin g)} (ha : a ∈ NondegenerateAdjointRepresentation _) : scaled_product_le k a ∈ NondegenerateAdjointRepresentation _ := by
  have := add_mem (scaled_product_sub_mem_adjoint (k := k) (n := 1) (t := k - 1) (by simp) (by simpa)) ha
  rwa [sub_add_cancel] at this

theorem auxiliary_substitution_scale (k : ℤ) (a b : auxiliary_index_type (Fin g)) : auxiliary_polynomial_substitution_1 (scaled_product_le k a) (scaled_product_le k b) = k * auxiliary_polynomial_substitution_1 a b := by
  simp [auxiliary_polynomial_substitution_1, scaled_product_le, mul_sub]

theorem exists_integer_scaled_pairing {a b : auxiliary_index_type (Fin g)} {m n : ℕ} (ha : m • a ∈ NondegenerateAdjointRepresentation _) (hb : n • b ∈ NondegenerateAdjointRepresentation _) :
    ∃ s : ℤ, m * n * auxiliary_polynomial_substitution_1 a b = s := by
  obtain ⟨s, -, e, -⟩ := IntegralPolynomials_4.adjoint_pairings_integral ha hb
  refine ⟨s, ?_⟩
  rw [← e]
  simp only [auxiliary_polynomial_substitution_1, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  ring

theorem exists_translate_nonzero_norm (s : Adj_101 Ω) (a : auxiliary_index_type (Fin g)) : ∃ b, 2 • b ∈ NondegenerateAdjointRepresentation _ ∧ EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing (a + b)) ≠ 0 := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (s.reduction_ne_zero_of_even even_two two_ne_zero ((2 : ℝ)⁻¹ • chain_of_injective_reindexing a))
  refine ⟨exists_coordinate_slice_degree_lt_three b, smul_slice_mem_adjoint two_ne_zero b, fun e => hb ?_⟩
  have : ((2 : ℕ) : ℝ) • (2 : ℝ)⁻¹ • chain_of_injective_reindexing a + field_range_le_of_ratios_generate b = chain_of_injective_reindexing (a + exists_coordinate_slice_degree_lt_three b) := by
    ext i <;> simp [chain_of_injective_reindexing, field_range_le_of_ratios_generate, exists_coordinate_slice_degree_lt_three]
  simp only [ComplexArithmetic.K.exi_110, trdeg_of_independent_coordinate_polynomials, this, e, mul_zero, Pi.zero_apply]

theorem scaled_coordinate_ne_zero (d : 2 ∣ r) (z : r ≠ 0) (s : Adj_101 Ω) {k t : ℤ} (h : k = 1 + (2 : ℕ) * t) :
    CoordinateComplexityBounds fun b : FiniteRelationWitnesses (Fin g) r => EvenAutomorphicFunctionConditions Ω (chain_of_injective_reindexing (scaled_product_le k (exists_coordinate_slice_degree_lt_three b))) ≠ 0 := fun b => by
  obtain ⟨u, u₁, finite_index_system_data⟩ := exists_translate_nonzero_norm s (scaled_product_le k (exists_coordinate_slice_degree_lt_three b))
  obtain ⟨b', e⟩ := exists_quadratic_slice_representative z (a := exists_coordinate_slice_degree_lt_three b + u) (by
    obtain ⟨x, rfl⟩ := d
    rw [smul_add]
    refine add_mem (smul_slice_mem_adjoint z b) ?_
    rw [mul_comm, mul_smul]
    exact nsmul_mem u₁ _)
  refine ⟨b', ?_, fun o => finite_index_system_data ?_⟩
  · convert sub_mem (nsmul_mem u₁ 2) (nsmul_mem e 4) using 1
    module
  · have := (automorphic_norm_of_orbit_approximation s one_ne_zero).eve_101 (scaled_product_le k (exists_coordinate_slice_degree_lt_three b')) _ (sub_mem (scaled_product_mem_adjoint k e) (scaled_product_sub_mem_adjoint h u₁))
    beta_reduce at this
    rw [o, mul_zero] at this
    rw [← this]
    congr 2
    simp only [map_sub, map_add]
    abel

end finite_place_sum.K.DifferentialGeneratingSystem

end
