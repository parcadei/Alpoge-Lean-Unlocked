module
public import P.LocalNumberFieldValuationCondition_M62110
public import P.ExistsAnalyticInverseAdd_M62924

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.is_trivial_valuation
open AlgebraicGeometry NumberField TopologicalSpace w_arith.V.SchemeSetting_1 w_arith.V.EffectiveForm_1 w_arith.MonotoneChainCompleteness.ProperIntegralVariety

variable {k : Type} [Field k] {V : ProperIntegralVariety k}

private theorem is_unit_at_one (x : V.X) : is_unit_at x (1 : V.K) :=
  ⟨one_ne_zero, ⟨1, map_one _⟩, by rw [inv_one]; exact ⟨1, map_one _⟩⟩

private theorem is_unit_pow {x : V.X} {u : V.K} (hu : is_unit_at x u) : ∀ m : ℕ, is_unit_at x (u ^ m)
  | 0 => by rw [pow_zero]; exact is_unit_at_one x
  | m + 1 => by rw [pow_succ]; exact (is_unit_pow hu m).mul hu

private theorem unit_condition_zpow {x : V.X} {u : V.K} (hu : is_unit_at x u) : ∀ m : ℤ, is_unit_at x (u ^ m)
  | .ofNat m => by rw [Int.ofNat_eq_natCast, zpow_natCast]; exact is_unit_pow hu m
  | .negSucc m => by rw [zpow_negSucc]; exact (is_unit_pow hu (m + 1)).exi_104

private theorem is_unit_at_prod {x : V.X} {ι : Type} (s : Finset ι) (u : ι → V.K)
    (hu : ∀ a ∈ s, is_unit_at x (u a)) :
    is_unit_at x (∏ a ∈ s, u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact is_unit_at_one x
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hu a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => hu b (Finset.mem_insert_of_mem hb))

section Values
variable {F : Type} [Field F] [Algebra k F] (P : V.FieldValuedPoint F)

private theorem value_one_1 : P.value_1 1 = 1 := by
  rw [← map_one (algebraMap k V.K), FieldValuedPoint.stalk_closed_point_to_apply, map_one]

private theorem theta_evaluation_formula {u : V.K} (hu : is_unit_at P.pt u) :
    ∀ m : ℕ, P.value_1 (u ^ m) = P.value_1 u ^ m
  | 0 => by rw [pow_zero, pow_zero, value_one_1]
  | m + 1 => by
    rw [pow_succ, pow_succ, P.theta_eq_base_mul_eval (is_unit_pow hu m).2.1 hu.2.1, theta_evaluation_formula hu m]

private theorem value_zpow_of_is_unit {u : V.K} (hu : is_unit_at P.pt u) :
    ∀ m : ℤ, P.value_1 (u ^ m) = P.value_1 u ^ m
  | .ofNat m => by rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, theta_evaluation_formula P hu]
  | .negSucc m => by
    rw [zpow_negSucc, zpow_negSucc, P.value_inv_of_ne_zero (is_unit_pow hu (m + 1)), theta_evaluation_formula P hu]

private theorem value_prod_of_is_unit {ι : Type} (s : Finset ι) (u : ι → V.K)
    (hu : ∀ a ∈ s, is_unit_at P.pt (u a)) :
    P.value_1 (∏ a ∈ s, u a) = ∏ a ∈ s, P.value_1 (u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, value_one_1]
  | insert a s ha ih =>
    have hs : ∀ b ∈ s, is_unit_at P.pt (u b) := fun b hb => hu b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      P.theta_eq_base_mul_eval (hu a (Finset.mem_insert_self a s)).2.1 (is_unit_at_prod s u hs).2.1, ih hs]

private theorem formal_series_relation_aeval_and_value {σ : Type} (τ : σ → V.K) (hτ : ∀ j, formal_series_relation P.pt (τ j))
    (H : MvPolynomial σ ℤ) :
    formal_series_relation P.pt (MvPolynomial.aeval τ H) ∧
      P.value_1 (MvPolynomial.aeval τ H) = MvPolynomial.aeval (P.value_1 ∘ τ) H := by
  induction H using MvPolynomial.induction_on with
  | C m =>
    have hm : MvPolynomial.aeval τ (MvPolynomial.C m) = algebraMap k V.K (m : k) := by simp
    rw [hm]
    refine ⟨formal_relation_constant _ _, ?_⟩
    rw [FieldValuedPoint.stalk_closed_point_to_apply]
    simp
  | add p q hp hq =>
    rw [map_add, map_add]
    exact ⟨(localRing_1 P.pt).add_mem hp.1 hq.1, by rw [P.value_derivation_add hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p j hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact ⟨(localRing_1 P.pt).mul_mem hp.1 (hτ j), by rw [P.theta_eq_base_mul_eval hp.1 (hτ j), hp.2]; rfl⟩

end Values

section Norms
variable (hL : AbsoluteValueExtensionLaws) {F : Type} [Field F] [NumberField F] (w : Place_1 F)
include hL

private theorem place_norm_positive {x : F} (hx : x ≠ 0) : 0 < w.norm x :=
  lt_of_le_of_ne ((hL F).1 w x x).2.2.1 (fun h => hx (((hL F).1 w x x).2.2.2.1.1 h.symm))

private theorem log_norm_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (w.norm (x * y)) = Real.log (w.norm x) + Real.log (w.norm y) := by
  rw [((hL F).1 w x y).1, Real.log_mul (place_norm_positive hL w hx).ne' (place_norm_positive hL w hy).ne']

private theorem log_norm_one : Real.log (w.norm 1) = 0 := by
  have h := log_norm_mul hL w (one_ne_zero (α := F)) one_ne_zero
  rw [mul_one] at h
  linarith

private theorem log_norm_pow {x : F} (hx : x ≠ 0) :
    ∀ m : ℕ, Real.log (w.norm (x ^ m)) = m * Real.log (w.norm x)
  | 0 => by rw [pow_zero, log_norm_one hL w]; simp
  | m + 1 => by
    rw [pow_succ, log_norm_mul hL w (pow_ne_zero m hx) hx, log_norm_pow hx m]
    push_cast
    ring

private theorem log_norm_zpow {x : F} (hx : x ≠ 0) :
    ∀ m : ℤ, Real.log (w.norm (x ^ m)) = m * Real.log (w.norm x)
  | .ofNat m => by rw [Int.ofNat_eq_natCast, zpow_natCast, log_norm_pow hL w hx]; simp
  | .negSucc m => by
    rw [zpow_negSucc, ((hL F).1 w (x ^ (m + 1)) 1).2.1, Real.log_inv, log_norm_pow hL w hx,
      Int.cast_negSucc]
    push_cast
    ring

private theorem log_norm_prod {ι : Type} (s : Finset ι) (x : ι → F) (hx : ∀ a ∈ s, x a ≠ 0) :
    Real.log (w.norm (∏ a ∈ s, x a)) = ∑ a ∈ s, Real.log (w.norm (x a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, log_norm_one hL w]
  | insert a s ha ih =>
    have hs : ∀ b ∈ s, x b ≠ 0 := fun b hb => hx b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      log_norm_mul hL w (hx a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.2 hs), ih hs]

private theorem log_bound_nonneg (N : ℕ+) : 0 ≤ Real.log (w.bound N) :=
  Real.log_nonneg ((hL F).2.1 w N 1).1

private theorem log_bound_mul_1 (N N' : ℕ+) :
    Real.log (w.bound (N * N')) = Real.log (w.bound N) + Real.log (w.bound N') := by
  have h1 := ((hL F).2.1 w N N').1
  have h2 := ((hL F).2.1 w N' N).1
  rw [((hL F).2.1 w N N').2.1, Real.log_mul (by linarith) (by linarith)]

private theorem log_ratio_nonpos : Real.log (w.bound 1) = 0 := by
  have h := log_bound_mul_1 hL w 1 1
  rw [mul_one] at h
  linarith

private theorem log_bound_pow (N : ℕ+) :
    ∀ m : ℕ, Real.log (w.bound (N ^ m)) = m * Real.log (w.bound N)
  | 0 => by rw [pow_zero, log_ratio_nonpos hL w]; simp
  | m + 1 => by
    rw [pow_succ, log_bound_mul_1 hL w, log_bound_pow N m]
    push_cast
    ring

private theorem log_bound_prod {ι : Type} (s : Finset ι) (N : ι → ℕ+) :
    Real.log (w.bound (∏ a ∈ s, N a)) = ∑ a ∈ s, Real.log (w.bound (N a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, log_ratio_nonpos hL w]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, log_bound_mul_1 hL w, ih]

end Norms

private theorem finite_bounded_int_mv_polynomials (e : ℕ) (σ : Type) [Finite σ] :
    {H : MvPolynomial σ ℤ | Bounded_1 e H}.Finite := by
  classical
  let φ : MvPolynomial σ ℤ → (σ → Fin (e + 1)) → ℤ := fun H m =>
    H.coeff (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))
  have hsupp : ∀ H : MvPolynomial σ ℤ, Bounded_1 e H → ∀ m ∈ H.support, ∀ i, m i ≤ e :=
    fun H hH m hm i => (MvPolynomial.monomial_le_degreeOf i hm).trans
      ((MvPolynomial.degreeOf_le_totalDegree H i).trans hH.1)
  have hcoeff : ∀ H : MvPolynomial σ ℤ, Bounded_1 e H → ∀ m, (H.coeff m).natAbs ≤ 2 ^ e := by
    intro H hH m
    by_cases hm : m ∈ H.support
    · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
        hm).trans hH.2
    · rw [MvPolynomial.notMem_support_iff.1 hm]
      simp
  refine Set.Finite.of_finite_image (f := φ) ?_ ?_
  · refine (Set.Finite.pi (t := fun _ => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e))
      fun _ => Set.finite_Icc _ _).subset ?_
    rintro _ ⟨H, hH, rfl⟩ m _
    have h1 := hcoeff H hH (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))
    have h2 : |φ H m| ≤ 2 ^ e := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast h1
    exact abs_le.1 h2
  · intro H hH H' h_le_7456 h
    ext m
    by_cases hm : ∀ i, m i ≤ e
    · have := congrFun h (fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩)
      simpa [φ] using this
    · push Not at hm
      obtain ⟨i, hi⟩ := hm
      rw [MvPolynomial.notMem_support_iff.1 (fun h' => absurd (hsupp H hH m h' i) (not_le.2 hi)),
        MvPolynomial.notMem_support_iff.1 (fun h' => absurd (hsupp H' h_le_7456 m h' i) (not_le.2 hi))]

private theorem rational_eval_of_projective_valuation [NumberField k] {n : ℕ} {τ : Fin n → V.K}
    (hτ : AlgebraicIndependent ℚ τ)
    {H : MvPolynomial (Fin n) ℤ} (hH : H ≠ 0) : MvPolynomial.aeval τ H ≠ 0 := by
  rw [← MvPolynomial.aeval_map_algebraMap ℚ]
  intro h
  apply hH
  have h2 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 := hτ (h.trans (map_zero _).symm)
  exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

private theorem exists_local_reconstruction [NumberField k] {q s : ℕ} (𝒜 : V.PolynomialReconstructionConditions q s) {F : Type} [Field F]
    [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F) (hP : ∀ i, P.pt ∈ (𝒜.U i).1) (w : Place_1 F) :
    ∃ i, 𝒜.local_reconstruction_condition P w i := by
  let M : Fin (q + 1) → ℝ := fun i => Finset.univ.fold max 1 fun j => w.norm (P.value_1 (𝒜.t i j))
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ M Finset.univ_nonempty
  refine ⟨i, hP i, fun i' _ B hB noe_100 j => ?_⟩
  have h1 : M i' ≤ B := (Finset.fold_max_le B).2 ⟨hB, fun j _ => noe_100 j⟩
  exact ((Finset.le_fold_max _).2 (Or.inr ⟨j, Finset.mem_univ j, le_rfl⟩)).trans
    ((hi i' (Finset.mem_univ _)).trans h1)

private theorem alg_111 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right two_pos h)⟩, hz⟩

private theorem regular_on_affine_prod {ι : Type} [Fintype ι] (D : ι → V.CartierDivisor) (n : ι → ℤ)
    (f : V.K) (hreg : ∀ x, formal_series_relation x (f * ∏ a, (D a).eqn x ^ n a)) (U : V.X.affineOpens)
    (h : ι → V.K)
    (hh : ∀ a, (D a).regular_on_affine U (h a)) : ∀ x ∈ U.1, formal_series_relation x (f * ∏ a, h a ^ n a) := by
  intro x hx
  have hsplit : f * ∏ a, h a ^ n a =
      (f * ∏ a, (D a).eqn x ^ n a) * ∏ a, (h a / (D a).eqn x) ^ n a := by
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← mul_zpow]
    congr 1
    field_simp [(D a).cartier_eqn_ne_zero x]
  rw [hsplit]
  exact (localRing_1 x).mul_mem (hreg x)
    (is_unit_at_prod _ _ fun a _ => unit_condition_zpow (hh a x hx) (n a)).2.1

private theorem exists_divisor_specialization [NumberField k] (hU : local_number_field_condition) {q s : ℕ} (𝒜 : V.PolynomialReconstructionConditions q s)
    (eva_108 : ∀ i, ∃ x, x ∈ (𝒜.U i).1) (e : ℕ) {ι : Type} [Finite ι] (D : ι → V.CartierDivisor) (f : V.K)
    (hf : f ≠ 0) : ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ x ∉ Z, (∀ i, x ∈ (𝒜.U i).1) ∧ is_unit_at x f ∧
      (∀ a, x ∉ (D a).log_has_finite_support_of_finite_ne_one) ∧ ∀ H : MvPolynomial (Fin V.dim) ℤ, H ≠ 0 → Bounded_1 e H →
        is_unit_at x (MvPolynomial.aeval 𝒜.τ H) := by
  obtain ⟨h1, h2, h3⟩ := hU k V
  let Φ : Set V.K := insert f ((fun H => MvPolynomial.aeval 𝒜.τ H) '' {H | H ≠ 0 ∧ Bounded_1 e H})
  have hΦ : Φ.Finite := (((finite_bounded_int_mv_polynomials e (Fin V.dim)).subset fun H hH => hH.2).image _).insert f
  have h0 : (0 : V.K) ∉ Φ := by
    rintro (h | ⟨H, hH, h⟩)
    · exact hf h.symm
    · exact rational_eval_of_projective_valuation 𝒜.independent hH.1 h
  obtain ⟨Z₁, h_loc_16244, h_arg_257⟩ := h1 Φ hΦ h0
  choose Z₂ h_loc_9389 h_arg_4600 using fun a => h2 (D a)
  let Z₃ : Closeds V.X := ⟨(⋂ i, ((𝒜.U i).1 : Set V.X))ᶜ,
    (isOpen_iInter_of_finite fun i => (𝒜.U i).1.isOpen).isClosed_compl⟩
  have h_ne_219 : Z₃ ≠ ⊤ := by
    intro h
    have hg : genericPoint V.X ∈ Z₃ := by rw [h]; exact trivial
    exact hg (Set.mem_iInter.2 fun i => generic_point_mem_open_of_mem (eva_108 i).choose_spec)
  obtain ⟨Z, int_109, hle⟩ := h3 (Option (Option ι)) (fun o => o.elim Z₁ fun o' => o'.elim Z₃ Z₂) (by
    rintro (_ | _ | a)
    exacts [h_loc_16244, h_ne_219, h_loc_9389 a])
  refine ⟨Z, int_109, fun x hx => ⟨?_, ?_, ?_, ?_⟩⟩
  · have h_loc_12155 : x ∉ Z₃ := fun h => hx (hle (some none) h)
    exact Set.mem_iInter.1 (not_not.1 h_loc_12155)
  · exact h_arg_257 x (fun h => hx (hle none h)) f (Set.mem_insert f _)
  · exact fun a h => hx (hle (some (some a)) (h_arg_4600 a h))
  · exact fun H hH hb => h_arg_257 x (fun h => hx (hle none h)) _
      (Set.mem_insert_of_mem f ⟨H, ⟨hH, hb⟩, rfl⟩)

end w_arith.MonotoneChainCompleteness.is_trivial_valuation

namespace w_arith.MonotoneChainCompleteness
open NumberField w_arith.V.SchemeSetting_1 w_arith.V.EffectiveForm_1 ProperIntegralVariety is_trivial_valuation

theorem valuation_is_trivial : is_trivial_valuation := by
  intro hL h_loc_14065 h_loc_6143 h_arg_1949 h_arg_8610 h_arg_7048 G h_loc_9701 k _ _ V ι _ D l n f hl hf hreg
  obtain ⟨q, s, 𝒜, eva_108, heq⟩ := h_loc_14065 k V ι D
  choose h hh using heq
  obtain ⟨g, hg⟩ : ∃ g, 𝒜.Pol_100 g := by
    choose integral_and_residue_independent hgs using fun i j => (h_loc_6143 k V 𝒜.τ 𝒜.independent).1 (𝒜.t i j)
    refine ⟨q + s + ∑ i, ∑ j, integral_and_residue_independent i j, Nat.le_add_right _ _, fun i j => alg_111 ?_ (hgs i j)⟩
    have h1 : integral_and_residue_independent i j ≤ ∑ j, integral_and_residue_independent i j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 : ∑ j, integral_and_residue_independent i j ≤ ∑ i, ∑ j, integral_and_residue_independent i j :=
      Finset.single_le_sum (f := fun i => ∑ j, integral_and_residue_independent i j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  have hmem : ∀ i, f * ∏ a, h a i ^ n a ∈ Algebra.adjoin k (Set.range (𝒜.t i)) := fun i =>
    ((𝒜.exists_derivation_test_family i) _).1
      (regular_on_affine_prod D n f hreg (𝒜.U i) (fun a => h a i) fun a => hh a i)
  choose N₁ hN₁ using fun i => h_arg_1949 k V (Fin s) (𝒜.t i) _ (hmem i) (counting_profile_condition_factorial (G g))
  choose N₂ hN₂ using fun a i =>
    h_arg_8610 k V (D a) (l a) (𝒜.U i) (h a i) s (𝒜.t i) (hl a) (hh a i) (𝒜.exists_derivation_test_family i)
      (counting_profile_condition_factorial (G g))
  obtain ⟨Z, int_109, h_mem_666⟩ := exists_divisor_specialization h_arg_7048 𝒜 eva_108 (G g) D f hf
  refine ⟨Z, ∏ i, (N₁ i * ∏ a, N₂ a i ^ (n a).natAbs), int_109, ?_⟩
  intro F _ _ _ P w hP
  obtain ⟨h_loc_16544, hPf, hPs, h_loc_14008⟩ := h_mem_666 P.pt hP
  have h_loc_13370 : ∀ i j, formal_series_relation P.pt (𝒜.t i j) := fun i j =>
    ((𝒜.exists_derivation_test_family i) (𝒜.t i j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) P.pt (h_loc_16544 i)
  rcases h_loc_9701 g k V q s 𝒜 hg F P h_loc_16544 with ⟨H, h_ne_zero_173, h_loc_24104, h_loc_9833⟩ | hb
  · exfalso
    have wed_100 := (formal_series_relation_aeval_and_value P 𝒜.τ (fun j => h_loc_13370 0 (𝒜.base j)) H).2
    rw [h_loc_9833] at wed_100
    exact (P.value_ne_zero_iff_is_unit_at_1.2 (h_loc_14008 H h_ne_zero_173 h_loc_24104)) wed_100
  obtain ⟨i, hi⟩ := exists_local_reconstruction 𝒜 P h_loc_16544 w
  have noe_100 := hb w i hi
  have h1 := (hN₁ i F P w (h_loc_13370 i) noe_100).2
  have h2 : ∀ a, |l a F P w + Real.log (w.norm (P.value_1 (h a i)))| ≤ Real.log (w.bound (N₂ a i)) :=
    fun a => hN₂ a i F P w (h_loc_16544 i) (hPs a) noe_100
  have hu : ∀ a, is_unit_at P.pt (h a i) := fun a => by
    have he : is_unit_at P.pt ((D a).eqn P.pt) := not_not.1 (hPs a)
    have := (hh a i P.pt (h_loc_16544 i)).mul he
    rwa [div_mul_cancel₀ _ ((D a).cartier_eqn_ne_zero P.pt)] at this
  have hne' : ∀ a, P.value_1 (h a i) ≠ 0 := fun a => P.value_ne_zero_iff_is_unit_at_1.2 (hu a)
  have eq_zero_of_rat_mul_integral : P.value_1 f ≠ 0 := P.value_ne_zero_iff_is_unit_at_1.2 hPf
  have com_102 : P.value_1 (f * ∏ a, h a i ^ n a) = P.value_1 f * ∏ a, P.value_1 (h a i) ^ n a := by
    rw [P.theta_eq_base_mul_eval hPf.2.1 (is_unit_at_prod _ _ fun a _ => unit_condition_zpow (hu a) (n a)).2.1,
      value_prod_of_is_unit P _ _ fun a _ => unit_condition_zpow (hu a) (n a)]
    exact congrArg _ (Finset.prod_congr rfl fun a _ => value_zpow_of_is_unit P (hu a) (n a))
  have exh_100 : Real.log (w.norm (P.value_1 (f * ∏ a, h a i ^ n a))) =
      Real.log (w.norm (P.value_1 f)) + ∑ a, (n a : ℝ) * Real.log (w.norm (P.value_1 (h a i))) := by
    rw [com_102, log_norm_mul hL w eq_zero_of_rat_mul_integral (Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ (hne' a)),
      log_norm_prod hL w _ _ fun a _ => zpow_ne_zero _ (hne' a)]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => log_norm_zpow hL w (hne' a) (n a))
  have hF : Real.log (w.norm (P.value_1 (f * ∏ a, h a i ^ n a))) ≤ Real.log (w.bound (N₁ i)) := by
    refine Real.log_le_log (place_norm_positive hL w ?_) h1
    rw [com_102]
    exact mul_ne_zero eq_zero_of_rat_mul_integral (Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ (hne' a))
  have h_loc_5629 : ∀ a, -((n a : ℝ) * Real.log (w.norm (P.value_1 (h a i)))) ≤
      (n a : ℝ) * l a F P w + ((n a).natAbs : ℝ) * Real.log (w.bound (N₂ a i)) := by
    intro a
    have habs : -((n a : ℝ) * (l a F P w + Real.log (w.norm (P.value_1 (h a i))))) ≤
        ((n a).natAbs : ℝ) * Real.log (w.bound (N₂ a i)) := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]
      exact mul_le_mul_of_nonneg_left (h2 a) (abs_nonneg _)
    linarith
  have hN : Real.log (w.bound (N₁ i)) + ∑ a, ((n a).natAbs : ℝ) * Real.log (w.bound (N₂ a i)) ≤
      Real.log (w.bound (∏ i, (N₁ i * ∏ a, N₂ a i ^ (n a).natAbs))) := by
    have hi' : Real.log (w.bound (N₁ i)) + ∑ a, ((n a).natAbs : ℝ) * Real.log (w.bound (N₂ a i)) =
        Real.log (w.bound (N₁ i * ∏ a, N₂ a i ^ (n a).natAbs)) := by
      rw [log_bound_mul_1 hL w, log_bound_prod hL w]
      exact congrArg _ (Finset.sum_congr rfl fun a _ => (log_bound_pow hL w _ _).symm)
    rw [hi', log_bound_prod hL w]
    exact Finset.single_le_sum
      (f := fun i => Real.log (w.bound (N₁ i * ∏ a, N₂ a i ^ (n a).natAbs)))
      (fun _ _ => log_bound_nonneg hL w _) (Finset.mem_univ i)
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h_loc_5629 a
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum
  linarith

end w_arith.MonotoneChainCompleteness
