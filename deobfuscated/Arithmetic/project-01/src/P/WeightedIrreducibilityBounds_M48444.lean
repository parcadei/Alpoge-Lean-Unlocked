import P.ExistsValuationComparisonFamily_M03534
import P.RowDependenceOrExistsInvertibleMinor_M81334
import P.FiniteRelationWitnesses_M99403
set_option autoImplicit false

noncomputable section
open MvPolynomial SmoothHypersurfaces_1
open Fintype (card)
namespace ProjectiveVarieties_1.E.valuation_absolute_value_bound_2
section
variable {K V V' J : Type} [Field K] {b k k' m : ℕ} {T : ℝ} {x y : K} {f g : MvPolynomial V K}
def WeightedIrreducibilityBounds (b : ℕ) (T : ℝ) (k : ℕ) (x : K) : Prop := IsIntegral ℤ ((b : K) ^ k * x) ∧ ∀ ι : K →+* ℂ, ‖ι x‖ ≤ T ^ k
def determinant_product_equations (b : ℕ) (T : ℝ) (k : ℕ) (f : MvPolynomial V K) : Prop := ∃ (I : Type) (_ : Fintype I) (α : I → V →₀ ℕ) (a : I → K),
  card I ≤ 2 ^ k ∧ (∀ i, (∀ v, α i v ≤ k) ∧ WeightedIrreducibilityBounds b T k (a i)) ∧ f = ∑ i, monomial (α i) (a i)
theorem WeightedIrreducibilityBounds.mul (h : WeightedIrreducibilityBounds b T k x) (h' : WeightedIrreducibilityBounds b T k' y) : WeightedIrreducibilityBounds b T (k + k') (x * y) :=
  ⟨by rw [pow_add, mul_mul_mul_comm]; exact h.1.mul h'.1, fun ι => by
    rw [map_mul, norm_mul, pow_add]; exact mul_le_mul (h.2 ι) (h'.2 ι) (norm_nonneg _) ((norm_nonneg _).trans (h.2 ι))⟩
theorem WeightedIrreducibilityBounds.size (h : WeightedIrreducibilityBounds b T k x) (exi_122 : 0 < b) (derivation_pairing : b ≤ T) : Pol_100 (T ^ k) x :=
  ⟨⟨b ^ k, pow_pos exi_122 k, by push_cast; gcongr, by push_cast; exact h.1⟩, h.2⟩
theorem determinant_product_equations.compare_compatible_matrix_images {α : V →₀ ℕ} (h : ∀ v, α v ≤ k) (h' : WeightedIrreducibilityBounds b T k x) : determinant_product_equations b T k (monomial α x) :=
  ⟨Unit, inferInstance, fun _ => α, fun _ => x, Nat.one_le_two_pow, fun _ => ⟨h, h'⟩, by simp⟩
theorem determinant_product_equations.mul (h : determinant_product_equations b T k f) (h' : determinant_product_equations b T k' g) : determinant_product_equations b T (k + k') (f * g) := by
  obtain ⟨I, _, α, a, c, s, rfl⟩ := h
  obtain ⟨I', _, α', a', c', s', rfl⟩ := h'
  exact ⟨I × I', inferInstance, fun i => α i.1 + α' i.2, fun i => a i.1 * a' i.2, by rw [Fintype.card_prod, pow_add]; exact Nat.mul_le_mul c c',
    fun i => ⟨fun v => add_le_add ((s _).1 v) ((s' _).1 v), (s _).2.mul (s' _).2⟩, by simp only [Fintype.sum_prod_type, Finset.sum_mul_sum, monomial_mul]⟩
variable (t : 2 ≤ T)
include t
theorem WeightedIrreducibilityBounds.int (n : ℤ) (h : n.natAbs ≤ 2 ^ k) : WeightedIrreducibilityBounds b T k (n : K) := by
  refine ⟨((isIntegral_natCast b).pow k).mul (isIntegral_intCast n), fun ι => ?_⟩
  rw [map_intCast, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]
  exact (Nat.cast_le.2 h).trans (by push_cast; gcongr)
theorem WeightedIrreducibilityBounds.linear_differential_operator_identity {n : ℕ} (h : n ≤ k) : WeightedIrreducibilityBounds b T k (n : K) := Int.cast_natCast (R := K) n ▸ WeightedIrreducibilityBounds.int t n (h.trans Nat.lt_two_pow_self.le)
theorem WeightedIrreducibilityBounds.tendsto_of_flat_valuation_transfer : WeightedIrreducibilityBounds b T k (1 : K) := Int.cast_one (R := K) ▸ WeightedIrreducibilityBounds.int t 1 Nat.one_le_two_pow
theorem WeightedIrreducibilityBounds.up (h : WeightedIrreducibilityBounds b T k x) (e : k ≤ k') : WeightedIrreducibilityBounds b T k' x := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le e
  exact mul_one x ▸ h.mul (WeightedIrreducibilityBounds.tendsto_of_flat_valuation_transfer t)
theorem determinant_product_equations.up (h : determinant_product_equations b T k f) (e : k ≤ k') : determinant_product_equations b T k' f :=
  let ⟨I, i, α, a, c, s, q⟩ := h
  ⟨I, i, α, a, c.trans (Nat.pow_le_pow_right two_pos e), fun i => ⟨fun v => ((s i).1 v).trans e, (s i).2.up t e⟩, q⟩
theorem determinant_product_equations.X (v : V) (e : 1 ≤ k) : determinant_product_equations b T k (X v : MvPolynomial V K) := by
  classical
  exact determinant_product_equations.compare_compatible_matrix_images (fun w => by rw [Finsupp.single_apply]; split_ifs <;> omega) (WeightedIrreducibilityBounds.tendsto_of_flat_valuation_transfer t)
theorem determinant_product_equations.pol_100 [Fintype J] {F : J → MvPolynomial V K} (c : card J ≤ 2 ^ m) (h : ∀ j, determinant_product_equations b T k (F j)) : determinant_product_equations b T (m + k) (∑ j, F j) := by
  choose I i α a d s q using h
  refine ⟨Σ j, I j, inferInstance, fun p => α p.1 p.2, fun p => a p.1 p.2, ?_, fun p => ⟨fun v => ((s _ _).1 v).trans le_add_self, (s _ _).2.up t le_add_self⟩,
    by rw [Fintype.sum_sigma]; exact Finset.sum_congr rfl fun j _ => q j⟩
  rw [Fintype.card_sigma, pow_add]
  exact (Finset.sum_le_card_nsmul _ _ _ fun j _ => d j).trans (Nat.mul_le_mul_right _ c)
theorem determinant_product_equations.witt_filtration_finset_prod (S : Finset J) {F : J → MvPolynomial V K} (h : ∀ j, determinant_product_equations b T k (F j)) : determinant_product_equations b T (S.card * k) (∏ j ∈ S, F j) := by
  induction S using Finset.cons_induction with
  | empty => exact determinant_product_equations.compare_compatible_matrix_images (α := 0) (fun _ => Nat.zero_le _) (WeightedIrreducibilityBounds.tendsto_of_flat_valuation_transfer t)
  | cons j S n ih => rw [Finset.prod_cons, Finset.card_cons, add_one_mul, add_comm]; exact (h j).mul ih
theorem determinant_product_equations.aev_100 (h : determinant_product_equations b T k f) (v : V) : determinant_product_equations b T (k + k) (pderiv v f) := by
  obtain ⟨I, i, α, a, c, s, rfl⟩ := h
  exact ⟨I, i, fun i => α i - Finsupp.single v 1, fun i => a i * α i v, c.trans (Nat.pow_le_pow_right two_pos le_add_self), fun i =>
    ⟨fun w => (Nat.sub_le _ _).trans (((s i).1 w).trans le_add_self), (s i).2.mul (WeightedIrreducibilityBounds.linear_differential_operator_identity t ((s i).1 v))⟩, by simp only [map_sum, pderiv_monomial]⟩
theorem determinant_product_equations.fg_adjoin_and_is_transcendence_basis [Fintype V] (h : determinant_product_equations b T k f) {G : V → MvPolynomial V' K} (h' : ∀ v, determinant_product_equations b T m (G v)) : determinant_product_equations b T (k + (k + card V * (k * m))) (aeval G f) := by
  obtain ⟨I, i, α, a, c, s, rfl⟩ := h
  simp only [map_sum, aeval_monomial, Finsupp.prod_fintype _ _ fun v => pow_zero (G v)]
  refine determinant_product_equations.pol_100 t c fun i => determinant_product_equations.mul (determinant_product_equations.compare_compatible_matrix_images (α := 0) (fun _ => Nat.zero_le _) (s i).2) (determinant_product_equations.witt_filtration_finset_prod t _ fun v => ?_)
  simpa using (determinant_product_equations.witt_filtration_finset_prod t (Finset.range (α i v)) fun _ => h' v).up t (Nat.mul_le_mul_right _ ((Finset.card_range _).trans_le ((s i).1 v)))
theorem determinant_product_equations.det {c : ℕ} {A : Matrix (Fin c) (Fin c) (MvPolynomial V K)} (h : ∀ i j, determinant_product_equations b T k (A i j)) : determinant_product_equations b T (c.factorial + (0 + c * k)) A.det := by
  rw [Matrix.det_apply']
  refine determinant_product_equations.pol_100 t (by rw [Fintype.card_perm, Fintype.card_fin]; exact Nat.lt_two_pow_self.le) fun σ => determinant_product_equations.mul ?_ (by simpa using determinant_product_equations.witt_filtration_finset_prod t Finset.univ fun i => h (σ i) i)
  rw [← map_intCast (C : K →+* MvPolynomial V K)]
  exact determinant_product_equations.compare_compatible_matrix_images (α := 0) (fun _ => le_rfl) (WeightedIrreducibilityBounds.int t _ (Int.units_natAbs _).le)
theorem determinant_product_equations.eval_two_relation_of_algebraic_coefficients (h : determinant_product_equations b T k f) (β : V →₀ ℕ) : WeightedIrreducibilityBounds b T (k + k) (f.coeff β) := by
  classical
  obtain ⟨I, i, α, a, c, s, rfl⟩ := h
  have z : ∀ i, WeightedIrreducibilityBounds b T k ((monomial (α i) (a i)).coeff β) := fun i => by
    rw [coeff_monomial]
    split_ifs
    exacts [(s i).2, Nat.cast_zero (R := K) ▸ WeightedIrreducibilityBounds.linear_differential_operator_identity t (Nat.zero_le _)]
  rw [coeff_sum]
  refine ⟨by rw [Finset.mul_sum]; exact IsIntegral.sum _ fun i _ => ((z i).up t le_add_self).1, fun ι => ?_⟩
  rw [map_sum, pow_add]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => (z i).2 ι)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 c).trans (by push_cast; gcongr)) (by positivity)
theorem determinant_product_equations.ev [Fintype V] (h : determinant_product_equations b T k f) {z : V → K} (h' : ∀ v, WeightedIrreducibilityBounds b T m (z v)) : WeightedIrreducibilityBounds b T (2 * (k + (k + card V * (k * m)))) (eval z f) := by
  have q := (h.fg_adjoin_and_is_transcendence_basis t (V' := Unit) (G := algebraMap K _ ∘ z) fun v => determinant_product_equations.compare_compatible_matrix_images (α := 0) (fun _ => Nat.zero_le _) (h' v)).eval_two_relation_of_algebraic_coefficients t 0
  rwa [aeval_algebraMap_apply, algebraMap_eq, coeff_zero_C, ← two_mul] at q
end

theorem scalar_tower_polynomial_comparison {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} (S : Finset (V →₀ ℕ)) (h : ∀ α ∈ S, ∀ v, α v ≤ k) : card S ≤ (k + 1) ^ card V := by
  simpa using Fintype.card_le_of_injective (fun (α : S) (v : V) => (⟨α.1 v, Nat.lt_succ_of_le (h _ α.2 v)⟩ : Fin (k + 1)))
    fun α β e => Subtype.ext (Finsupp.ext fun v => congrArg Fin.val (congrFun e v))
theorem exists_valuation_adapted_coordinates {K V : Type} [Field K] {u : ℕ} {H : ℝ} {F : MvPolynomial V K} (H1 : 1 ≤ H) (u1 : 1 ≤ u) (c : card F.support ≤ u) (d : ∀ α ∈ F.support, ∀ v, α v ≤ u)
    (h : ∀ α, Pol_100 H (F.coeff α)) : 2 ≤ (2 * H) ^ u ∧ ∃ b : ℕ, 0 < b ∧ b ≤ (2 * H) ^ u ∧ determinant_product_equations b ((2 * H) ^ u) u F := by
  classical
  choose b exi_122 evr_100 blm_100 using fun α => (h α).1
  have a : 2 * H ≤ (2 * H) ^ u := le_self_pow₀ (by linarith) (by omega)
  have t : 2 ≤ (2 * H) ^ u := by linarith
  refine ⟨t, ∏ α : F.support, b α, Finset.prod_pos fun α _ => exi_122 α, ?_, F.support, inferInstance, Subtype.val, fun α => F.coeff α, c.trans Nat.lt_two_pow_self.le,
    fun α => ⟨d _ α.2, WeightedIrreducibilityBounds.up t ⟨?_, fun ι => ((h α).2 ι).trans (by rw [pow_one]; linarith)⟩ u1⟩, F.as_sum.trans (Finset.sum_coe_sort _ _).symm⟩
  · rw [Nat.cast_prod]
    exact ((Finset.prod_le_prod₀ (g := fun _ => 2 * H) (fun (α : F.support) _ => Nat.cast_nonneg (b α)) fun α _ => (evr_100 α.1).trans (by linarith)).trans_eq (Finset.prod_const _)).trans
      (pow_le_pow_right₀ (by linarith) (Finset.card_univ.trans_le c))
  · rw [pow_one, ← Finset.prod_erase_mul _ _ (Finset.mem_univ α), Nat.cast_mul, mul_assoc]
    exact (isIntegral_natCast _).mul (blm_100 α)
theorem smooth_exterior_expression {K Y : Type} [Zero K] [Fintype Y] {c : ℕ} (v : Y → K) (h : card Y ≤ c) : ∃ y : Fin c → K, (∀ i, v i ∈ Set.range y) ∧ ∀ i, y i ∈ insert 0 (Set.range v) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (h.trans_eq (Fintype.card_fin c).symm)
  refine ⟨Function.extend e v 0, fun i => ⟨e i, e.injective.extend_apply _ _ i⟩, fun i => ?_⟩
  by_cases q : ∃ a, e a = i
  · obtain ⟨a, rfl⟩ := q
    exact .inr ⟨a, (e.injective.extend_apply _ _ a).symm⟩
  · exact .inl (Function.extend_apply' _ _ _ q)
theorem multiadditive_extension {s N d : ℕ} {A : Type} [CommRing A] {F : matrix_coordinate_polynomial s N A} (h : matrix_polynomial_degree_bound d F) (Y : Matrix (Fin N) (Fin N) A) : matrix_polynomial_degree_bound d (transform_matrix_polynomial Y F) := differential_field_condition_11.matrix_degree_iff_weighted_homogeneous.2 fun l =>
  IsWeightedHomogeneous.sum _ _ _ fun l' _ => IsWeightedHomogeneous.sum _ _ _ fun i _ => IsWeightedHomogeneous.sum _ _ _ fun j _ =>
    IsWeightedHomogeneous.C_mul (fun α n => by
      rw [← mem_support_iff, support_X_mul, Finset.mem_map] at n
      obtain ⟨γ, n, rfl⟩ := n
      rw [mem_support_iff, coeff_pderiv] at n
      rw [← differential_field_condition_11.matrix_degree_iff_weighted_homogeneous.1 h l (left_ne_zero_of_mul n), addLeftEmbedding_apply, map_add, map_add, add_comm, Finsupp.weight_single, Finsupp.weight_single]
      rfl) _
theorem auxiliary_quartic_bounds {u v c f : ℕ} (u1 : 1 ≤ u) (wed_100 : v ≤ u) (hc : c ≤ u) (hf : f ≤ u) : u ≤ u ^ 4 ∧ u + (u + v * (u * u)) ≤ 11 * u ^ 4 ∧
    f + (0 + c * (u + (u + v * (u * u)) + (u + (u + v * (u * u))))) ≤ 11 * u ^ 4 ∧
    2 * (u + (u + (u + u)) + (u + (u + (u + u)) + v * ((u + (u + (u + u))) * u))) ≤ 24 * u ^ 4 := by
  have a1 : u ^ 1 ≤ u ^ 4 := Nat.pow_le_pow_right u1 (by omega)
  have a2 : u ^ 2 ≤ u ^ 4 := Nat.pow_le_pow_right u1 (by omega)
  have a3 : u ^ 3 ≤ u ^ 4 := Nat.pow_le_pow_right u1 (by omega)
  have evr_100 := Nat.mul_le_mul_right (u * u) wed_100
  have blm_100 : c * (u + (u + v * (u * u)) + (u + (u + v * (u * u)))) ≤ u * (u + (u + u * (u * u)) + (u + (u + u * (u * u)))) := by gcongr
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
abbrev MonomialPhaseOperator (N k : ℕ) : Type := ↥(Finset.finsuppAntidiag (Finset.univ : Finset (Fin N)) k)
section
variable {N k : ℕ} {A : Type} [CommRing A]
theorem local_congruence_of_intertwining {α : Fin N →₀ ℕ} : α ∈ Finset.finsuppAntidiag Finset.univ k ↔ α.degree = k := by
  rw [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum, and_iff_left (Finset.subset_univ _)]
theorem monomial_exponent_le_degree (α : MonomialPhaseOperator N k) (v : Fin N) : α.1 v ≤ k := (Finsupp.le_degree v α.1).trans_eq (local_congruence_of_intertwining.1 α.2)
theorem sum_mul_pow_eq_pow_mul_sum {f : is_polynomial_map N A} (h : f.IsHomogeneous k) : f = ∑ β : MonomialPhaseOperator N k, monomial β.1 (f.coeff β.1) :=
  f.as_sum.trans ((Finset.sum_subset (fun α n => local_congruence_of_intertwining.2 (by_contra fun q => mem_support_iff.1 n (h.coeff_eq_zero q))) fun α _ n => by
    rw [notMem_support_iff.1 n, map_zero]).trans (Finset.sum_coe_sort _ _).symm)
theorem exists_ring_realization_of_stabilizer (v : MonomialPhaseOperator N k → A) : (∑ β : MonomialPhaseOperator N k, monomial β.1 (v β) : is_polynomial_map N A).IsHomogeneous k := IsHomogeneous.sum _ _ _ fun β _ => isHomogeneous_monomial _ (local_congruence_of_intertwining.1 β.2)
theorem intermediate_field_of_polynomial_hypotheses (v : MonomialPhaseOperator N k → A) (γ : Fin N →₀ ℕ) : (∑ β : MonomialPhaseOperator N k, monomial β.1 (v β) : is_polynomial_map N A).coeff γ ∈ insert 0 (Set.range v) := by
  by_cases h : γ.degree = k
  · exact .inr ⟨⟨γ, local_congruence_of_intertwining.2 h⟩, by simp [coeff_sum, coeff_monomial, ← Subtype.ext_iff (a2 := ⟨γ, local_congruence_of_intertwining.2 h⟩)]⟩
  · exact .inl ((exists_ring_realization_of_stabilizer v).coeff_eq_zero h)
variable {J : Type} [Fintype J] (G : J → is_polynomial_map N A) (n : J → ℕ)
def exists_homogeneous_decomposition_2 (k : ℕ) : Matrix (MonomialPhaseOperator N k) (Σ j, MonomialPhaseOperator N (n j)) A := .of fun α p => (monomial p.2.1 1 * G p.1).coeff α.1
theorem coeff_eq_sum_mul (v : (Σ j, MonomialPhaseOperator N (n j)) → A) (α : MonomialPhaseOperator N k) : (∑ j, (∑ β : MonomialPhaseOperator N (n j), monomial β.1 (v ⟨j, β⟩)) * G j).coeff α.1 = ∑ p, exists_homogeneous_decomposition_2 G n k α p * v p := by
  simp only [Finset.sum_mul, coeff_sum, Fintype.sum_sigma, exists_homogeneous_decomposition_2, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β _ => ?_
  rw [mul_comm _ (v _), ← coeff_C_mul, ← mul_assoc, C_mul_monomial, mul_one]
theorem exists_germ_transform (h : ∀ α : MonomialPhaseOperator N k, ∃ q : J → is_polynomial_map N A, (∀ j, (q j).IsHomogeneous (n j)) ∧ monomial α.1 1 = ∑ j, q j * G j) (y : MonomialPhaseOperator N k → A)
    (z : ∀ p, ∑ α, exists_homogeneous_decomposition_2 G n k α p * y α = 0) : y = 0 := funext fun α => by
  obtain ⟨q, a, e⟩ := h α
  have := fun β : MonomialPhaseOperator N k => coeff_eq_sum_mul G n (fun p => (q p.1).coeff p.2.1) β
  simp only [← sum_mul_pow_eq_pow_mul_sum (a _), ← e, coeff_monomial, ← Subtype.ext_iff] at this
  calc y α = ∑ β, (if α = β then 1 else 0) * y β := by simp
    _ = 0 := by
      simp only [this, Finset.sum_mul, mul_right_comm]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, z, zero_mul, Finset.sum_const_zero]
theorem exists_local_modular_solution {m : J → ℕ} (h : ∀ j, (G j).IsHomogeneous (m j) ∧ n j + m j = k) {B : Matrix (Σ j, MonomialPhaseOperator N (n j)) (MonomialPhaseOperator N k) A} (e : exists_homogeneous_decomposition_2 G n k * B = 1) (α : MonomialPhaseOperator N k) :
    monomial α.1 1 = ∑ j, (∑ β : MonomialPhaseOperator N (n j), monomial β.1 (B ⟨j, β⟩ α)) * G j := by
  rw [sum_mul_pow_eq_pow_mul_sum (IsHomogeneous.sum _ _ _ fun j _ => (h j).2 ▸ (exists_ring_realization_of_stabilizer fun β => B ⟨j, β⟩ α).mul (h j).1)]
  simp only [coeff_eq_sum_mul G n (B · α), ← Matrix.mul_apply, e, Matrix.one_apply, apply_ite (monomial _), map_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
end
theorem exists_common_exceptional_integer {K μ ν : Type} [Field K] [Fintype μ] [DecidableEq μ] (O : ValuationSubring K) (A : Matrix μ ν O)
    (h : ∀ y : μ → IsLocalRing.ResidueField O, (∀ t, ∑ r, A.map (IsLocalRing.residue O) r t * y r = 0) → y = 0) :
    (∀ i j, A.map O.subtype i j ∈ O) ∧ ∃ I : μ → ν, O.valuation ((A.map O.subtype).submatrix id I).det = 1 := by
  obtain ⟨I, n⟩ := analytic_section_polynomial_bound.row_100 _ h
  have u : IsUnit (A.submatrix id I).det := (IsLocalRing.residue_ne_zero_iff_isUnit _).1 (((RingHom.map_det _ _).trans (Matrix.det_transpose _).symm).trans_ne n)
  exact ⟨fun i j => (A i j).2, I, (congrArg _ (O.subtype.map_det (A.submatrix id I)).symm).trans ((O.valuation_eq_one_iff _).1 u)⟩
end ProjectiveVarieties_1.E.valuation_absolute_value_bound_2
