module
public import P.FieldValuedPoint_M53298
public import P.Bounded_M51105

@[expose] public section

noncomputable section

namespace w_arith.V.FieldValuedPoint
variable {K F : Type} [Field K] [Field F] (z : w_arith.V.FieldValuedPoint K F)

theorem val_eq_hom_of_mem {u : K} (hu : u ∈ z.A) : z.val u = z.φ ⟨u, hu⟩ := by
  simp [w_arith.V.FieldValuedPoint.val, hu]

theorem place_val_zero : z.val 0 = 0 := by
  rw [z.val_eq_hom_of_mem z.A.zero_mem]
  exact map_zero z.φ

theorem val_100 : z.val 1 = 1 := by
  rw [z.val_eq_hom_of_mem z.A.one_mem]
  exact map_one z.φ

theorem val_nat_cast (n : ℕ) : z.val (n : K) = n := by
  rw [z.val_eq_hom_of_mem (natCast_mem z.A n)]
  exact (congrArg z.φ (Subtype.ext (by simp))).trans (map_natCast z.φ n)

theorem val_int_cast (n : ℤ) : z.val (n : K) = n := by
  rw [z.val_eq_hom_of_mem (intCast_mem z.A n)]
  exact (congrArg z.φ (Subtype.ext (by simp))).trans (map_intCast z.φ n)

theorem has_value_at_add {u v : K} (hu : u ∈ z.A) (wed_100 : v ∈ z.A) : z.val (u + v) = z.val u + z.val v := by
  rw [z.val_eq_hom_of_mem hu, z.val_eq_hom_of_mem wed_100, z.val_eq_hom_of_mem (z.A.add_mem hu wed_100), ← map_add]
  rfl

theorem residue_congr_mul {u v : K} (hu : u ∈ z.A) (wed_100 : v ∈ z.A) : z.val (u * v) = z.val u * z.val v := by
  rw [z.val_eq_hom_of_mem hu, z.val_eq_hom_of_mem wed_100, z.val_eq_hom_of_mem (z.A.mul_mem hu wed_100), ← map_mul]
  rfl

theorem valuation_bound_of_curve_expansion {u : K} (hu : u ∈ z.A) (n : ℕ) : z.val (u ^ n) = z.val u ^ n := by
  rw [z.val_eq_hom_of_mem hu, z.val_eq_hom_of_mem (pow_mem hu n), ← map_pow]
  rfl

end w_arith.V.FieldValuedPoint

namespace Corollaries_1.GeneratedCotangent_1.EffectiveForm_1.pointed_polynomial_specialization_condition
open MvPolynomial w_arith.V.EffectiveForm_1

theorem nonarchimedean_sum_le_of_forall_le_2 {F ι : Type} [Field F] {v : AbsoluteValue F ℝ}
    (wed_100 : IsNonarchimedean v) (s : Finset ι) (f : ι → F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, v (f i) ≤ C) : v (∑ i ∈ s, f i) ≤ C :=
  Finset.sum_induction f (fun x => v x ≤ C) (fun a b ha hb => (wed_100 a b).trans (max_le ha hb))
    (by simpa using hC) h

theorem abs_int_cast_le {F : Type} [Field F] (v : AbsoluteValue F ℝ) (c : ℤ) :
    v (c : F) ≤ c.natAbs ∧ (IsNonarchimedean v → v (c : F) ≤ 1) := by
  refine ⟨?_, fun wed_100 => wed_100.apply_intCast_le_one (by simp) (map_one v) (fun a => map_neg_eq_map v a)⟩
  rw [← v.apply_natAbs_eq]
  exact v.apply_nat_le_self _

theorem valuation_aeval_bound_2 {F σ : Type} [Field F] (v : AbsoluteValue F ℝ) {P : MvPolynomial σ ℤ}
    {g : ℕ} (hP : Bounded_1 g P) (x : σ → F) {N : ℝ} (hN : 1 ≤ N) (hx : ∀ i, v (x i) ≤ N) :
    v (aeval x P) ≤ 2 ^ g * N ^ g ∧ (IsNonarchimedean v → v (aeval x P) ≤ N ^ g) := by
  have lie_103 : (0 : ℝ) ≤ N := zero_le_one.trans hN
  have hmono : ∀ a ∈ P.support, v (a.prod fun i k => x i ^ k) ≤ N ^ g := by
    intro a ha
    rw [Finsupp.prod, map_prod]
    calc ∏ i ∈ a.support, v (x i ^ a i) ≤ ∏ i ∈ a.support, N ^ a i :=
          Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => by
            rw [map_pow]; exact pow_le_pow_left₀ (by positivity) (hx i) _
      _ = N ^ (∑ i ∈ a.support, a i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ N ^ g := pow_le_pow_right₀ hN ((le_totalDegree ha).trans hP.1)
  have h_loc_5629 : ∀ a ∈ P.support,
      v (aeval x (monomial a (P.coeff a))) ≤ (P.coeff a).natAbs * N ^ g ∧
        (IsNonarchimedean v → v (aeval x (monomial a (P.coeff a))) ≤ N ^ g) := by
    intro a ha
    rw [aeval_monomial, map_mul, algebraMap_int_eq, eq_intCast]
    have hc := abs_int_cast_le v (P.coeff a)
    refine ⟨mul_le_mul hc.1 (hmono a ha) (by positivity) (by positivity), fun wed_100 => ?_⟩
    calc v (P.coeff a : F) * v (a.prod fun i k => x i ^ k) ≤ 1 * N ^ g :=
          mul_le_mul (hc.2 wed_100) (hmono a ha) (by positivity) zero_le_one
      _ = N ^ g := one_mul _
  have hsum : aeval x P = ∑ a ∈ P.support, aeval x (monomial a (P.coeff a)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [hsum]
  refine ⟨?_, fun wed_100 =>
    nonarchimedean_sum_le_of_forall_le_2 wed_100 _ _ (by positivity) fun a ha => (h_loc_5629 a ha).2 wed_100⟩
  calc v (∑ a ∈ P.support, aeval x (monomial a (P.coeff a)))
      ≤ ∑ a ∈ P.support, v (aeval x (monomial a (P.coeff a))) := v.sum_le _ _
    _ ≤ ∑ a ∈ P.support, ((P.coeff a).natAbs : ℝ) * N ^ g :=
        Finset.sum_le_sum fun a ha => (h_loc_5629 a ha).1
    _ = ((∑ a ∈ P.support, (P.coeff a).natAbs : ℕ) : ℝ) * N ^ g := by
        push_cast; rw [Finset.sum_mul]
    _ ≤ 2 ^ g * N ^ g := by
        gcongr
        exact_mod_cast hP.2

theorem place_aeval {K F σ : Type} [Field K] [Field F] (φ : w_arith.V.FieldValuedPoint K F) (x : σ → K)
    (hx : ∀ i, x i ∈ φ.A) (P : MvPolynomial σ ℤ) :
    aeval x P ∈ φ.A ∧ φ.val (aeval x P) = aeval (fun i => φ.val (x i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : aeval x (C a) = ((a : K)) := by simp
    have h' : aeval (fun i => φ.val (x i)) (C a) = ((a : F)) := by simp
    rw [h, h']
    refine ⟨intCast_mem φ.A a, ?_⟩
    rw [φ.val_eq_hom_of_mem (intCast_mem φ.A a)]
    exact (congrArg φ.φ (Subtype.ext (by simp))).trans (map_intCast φ.φ a)
  | add p q hp hq =>
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ := hq
    rw [map_add, map_add, ← hp2, ← rat_norm_inv_two_le_one]
    refine ⟨φ.A.add_mem hp1 tangent_size_one_of_height_axioms, ?_⟩
    rw [φ.val_eq_hom_of_mem (φ.A.add_mem hp1 tangent_size_one_of_height_axioms), φ.val_eq_hom_of_mem hp1, φ.val_eq_hom_of_mem tangent_size_one_of_height_axioms]
    exact map_add φ.φ ⟨_, hp1⟩ ⟨_, tangent_size_one_of_height_axioms⟩
  | mul_X p i hp =>
    obtain ⟨hp1, hp2⟩ := hp
    rw [map_mul, map_mul, aeval_X, aeval_X, ← hp2]
    refine ⟨φ.A.mul_mem hp1 (hx i), ?_⟩
    rw [φ.val_eq_hom_of_mem (φ.A.mul_mem hp1 (hx i)), φ.val_eq_hom_of_mem hp1, φ.val_eq_hom_of_mem (hx i)]
    exact map_mul φ.φ ⟨_, hp1⟩ ⟨_, hx i⟩

theorem place_val_linear_combination {K F ι : Type} [Field K] [Field F] (φ : w_arith.V.FieldValuedPoint K F) (s : Finset ι)
    (f : ι → K) (hf : ∀ i, f i ∈ φ.A) :
    (∑ i ∈ s, f i) ∈ φ.A ∧ φ.val (∑ i ∈ s, f i) = ∑ i ∈ s, φ.val (f i) := by
  simpa using place_aeval φ f hf (∑ i ∈ s, X i)

theorem det_mem_and_map_1 {K F : Type} [Field K] [Field F] (φ : w_arith.V.FieldValuedPoint K F) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (hM : ∀ i j, M i j ∈ φ.A) :
    M.det ∈ φ.A ∧ φ.val M.det = (Matrix.of fun i j => φ.val (M i j)).det := by
  let N : Matrix (Fin n) (Fin n) φ.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have hN : M.det = φ.A.subtype N.det := by
    rw [RingHom.map_det]
    congr 1
  refine ⟨hN ▸ N.det.2, ?_⟩
  rw [φ.val_eq_hom_of_mem (hN ▸ N.det.2)]
  have : (⟨M.det, hN ▸ N.det.2⟩ : φ.A) = N.det := Subtype.ext hN
  rw [this, RingHom.map_det]
  congr 1
  ext i j
  simp [N, φ.val_eq_hom_of_mem (hM i j)]

theorem det_row_sum_expand {R : Type} [CommRing R] {n : ℕ} {κ : Type} [Fintype κ] (α : Fin n → κ → R)
    (V : κ → Fin n → R) :
    (Matrix.of fun i j => ∑ c, α i c * V c j).det =
      ∑ L : Fin n → κ, (∏ i, α i (L i)) * (Matrix.of fun i j => V (L i) j).det := by
  classical
  have h : (Matrix.of fun i j => ∑ c, α i c * V c j) = fun i => ∑ c, α i c • V c := by
    ext i j; simp [Finset.sum_apply]
  rw [h]
  have := (Matrix.detRowAlternating (R := R) (n := Fin n)).toMultilinearMap.map_sum
    (fun i c => α i c • V c)
  change Matrix.detRowAlternating _ = _
  rw [← AlternatingMap.coe_multilinearMap, this]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  rfl

theorem absolute_value_sum_of_products_bound {F κ : Type} [Field F] [Fintype κ] (v : AbsoluteValue F ℝ) {n : ℕ}
    (α : Fin n → κ → F) (V : κ → Fin n → F) {A InvolutionPreservingRepresentation : ℝ} (h_ne_zero_861 : 0 ≤ A) (hA : ∀ i c, v (α i c) ≤ A)
    (first_period_eq : 0 ≤ InvolutionPreservingRepresentation) (hM : ∀ L : Fin n → κ, v (Matrix.of fun i j => V (L i) j).det ≤ InvolutionPreservingRepresentation) :
    v (Matrix.of fun i j => ∑ c, α i c * V c j).det ≤ (Fintype.card κ : ℝ) ^ n * (A ^ n * InvolutionPreservingRepresentation) ∧
      (IsNonarchimedean v → v (Matrix.of fun i j => ∑ c, α i c * V c j).det ≤ A ^ n * InvolutionPreservingRepresentation) := by
  have h_loc_5629 : ∀ L : Fin n → κ,
      v ((∏ i, α i (L i)) * (Matrix.of fun i j => V (L i) j).det) ≤ A ^ n * InvolutionPreservingRepresentation := by
    intro L
    rw [map_mul, map_prod]
    refine mul_le_mul ?_ (hM L) (by positivity) (by positivity)
    calc ∏ i, v (α i (L i)) ≤ ∏ _i : Fin n, A :=
          Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => hA i _
      _ = A ^ n := by simp
  rw [det_row_sum_expand]
  refine ⟨?_, fun wed_100 => nonarchimedean_sum_le_of_forall_le_2 wed_100 _ _ (by positivity) fun L _ => h_loc_5629 L⟩
  calc v (∑ L : Fin n → κ, (∏ i, α i (L i)) * (Matrix.of fun i j => V (L i) j).det)
      ≤ ∑ L : Fin n → κ, v ((∏ i, α i (L i)) * (Matrix.of fun i j => V (L i) j).det) :=
        v.sum_le _ _
    _ ≤ ∑ _L : Fin n → κ, A ^ n * InvolutionPreservingRepresentation := Finset.sum_le_sum fun L _ => h_loc_5629 L
    _ = (Fintype.card κ : ℝ) ^ n * (A ^ n * InvolutionPreservingRepresentation) := by simp

end Corollaries_1.GeneratedCotangent_1.EffectiveForm_1.pointed_polynomial_specialization_condition
