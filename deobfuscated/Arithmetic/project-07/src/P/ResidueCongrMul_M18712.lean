module
public import P.SpecializedSeriesCoefficients_M63656
public import P.ValuationAlgebraMap_M06160

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open w_arith.V

namespace specialized_series_coefficients

section Point
variable {L F : Type} [Field L] [Field F] (z : FieldValuedPoint L F)

private theorem val_eq_hom_of_mem {a : L} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [FieldValuedPoint.val, h]

private theorem place_val_zero : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem z z.A.zero_mem]
  exact map_zero z.φ

private theorem residue_congr_mul {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [val_eq_hom_of_mem z (z.A.mul_mem ha hb), val_eq_hom_of_mem z ha, val_eq_hom_of_mem z hb, ← map_mul]
  rfl

private theorem val_sub_1 {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a - b) = z.val a - z.val b := by
  rw [val_eq_hom_of_mem z (z.A.sub_mem ha hb), val_eq_hom_of_mem z ha, val_eq_hom_of_mem z hb, ← map_sub]
  rfl

private theorem has_value_at_prod {ι : Type} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∏ i ∈ s, f i) = ∏ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, val_eq_hom_of_mem z z.A.one_mem]
    exact map_one z.φ
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      residue_congr_mul z (h i (Finset.mem_insert_self i s))
        (z.A.prod_mem fun k hk => h k (Finset.mem_insert_of_mem hk)),
      ih fun k hk => h k (Finset.mem_insert_of_mem hk)]

private theorem coeff_projective_functional {A : Type} (H : MvPolynomial A L) (β : A →₀ ℕ) :
    (projective_functional z H).coeff β = z.val (H.coeff β) := by
  classical
  rw [projective_functional, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, place_val_zero]

private theorem projective_functional_map_subtype {A : Type} (p : MvPolynomial A z.A) :
    projective_functional z (MvPolynomial.map z.A.subtype p) = MvPolynomial.map z.φ p := by
  ext β
  rw [coeff_projective_functional, MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  exact val_eq_hom_of_mem z (p.coeff β).2

end Point

private theorem map_sequence_truncation {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (a : ℕ → R)
    (D : ℕ) :
    f (sequence_truncation_value a D) = sequence_truncation_value (fun m => f (a m)) D := by
  rw [sequence_truncation_value, sequence_truncation_value, RingHom.map_det]
  congr 1

private theorem specialization_of_series_family {L F E A : Type} [Field L] [Field F] [Field E] [Algebra F E]
    (z : FieldValuedPoint L F) (v : A → E) (a : ℕ → MvPolynomial A L)
    (ha : ∀ m, a m ∈ (MvPolynomial.map (σ := A) z.A.subtype).range) (D : ℕ) :
    MvPolynomial.aeval v (projective_functional z (sequence_truncation_value a D)) =
      sequence_truncation_value (fun m => MvPolynomial.aeval v (projective_functional z (a m))) D := by
  choose a' ha' using fun m => RingHom.mem_range.1 (ha m)
  have h1 : sequence_truncation_value a D = MvPolynomial.map z.A.subtype (sequence_truncation_value a' D) := by
    rw [map_sequence_truncation]
    simp only [ha']
  let Ψ : MvPolynomial A z.A →+* E :=
    (MvPolynomial.aeval v).toRingHom.comp (MvPolynomial.map z.φ)
  have h2 : ∀ p, MvPolynomial.aeval v (projective_functional z (MvPolynomial.map z.A.subtype p)) = Ψ p :=
      fun p => by
    rw [projective_functional_map_subtype]
    rfl
  rw [h1, h2, map_sequence_truncation]
  congr 1
  funext m
  rw [← ha' m, h2]

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {𝓑 : Med_100 F K}
  {P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ Empty)} {z : FieldValuedPoint P.L F}

omit [NumberField F] in
private theorem elimination_bound_of_support (h_mem_781 : ∀ a, ∀ f ∈ z.A, exists_integral_curve_on_compact P a f ∈ z.A)
    (hinv : ∀ m : ℕ, ((m.factorial : P.L))⁻¹ ∈ z.A) {f : P.L} (hf : f ∈ z.A) (m : ℕ) :
    transform_polynomial_atlas P f m ∈ (MvPolynomial.map (σ := 𝓑.sta_100) z.A.subtype).range := by
  have step : ∀ p ∈ (MvPolynomial.map (σ := 𝓑.sta_100) z.A.subtype).range,
      standard_monomial_polynomial P p ∈ (MvPolynomial.map (σ := 𝓑.sta_100) z.A.subtype).range := by
    rintro _ ⟨p, rfl⟩
    refine Subring.sum_mem _ fun a _ =>
      Subring.mul_mem _ ⟨MvPolynomial.X a, MvPolynomial.map_X _ _⟩
        (Subring.sum_mem _ fun β _ => ?_)
    have hc : exists_integral_curve_on_compact P a ((MvPolynomial.map z.A.subtype p).coeff β) ∈ z.A := by
      rw [MvPolynomial.coeff_map]
      exact h_mem_781 a _ (p.coeff β).2
    exact ⟨MvPolynomial.monomial β ⟨_, hc⟩, MvPolynomial.map_monomial _ _ _⟩
  have it : ∀ n, (standard_monomial_polynomial P)^[n] (MvPolynomial.C f) ∈
      (MvPolynomial.map (σ := 𝓑.sta_100) z.A.subtype).range := by
    intro n
    induction n with
    | zero => exact ⟨MvPolynomial.C ⟨f, hf⟩, MvPolynomial.map_C _ _⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact step _ ih
  rw [transform_polynomial_atlas, MvPolynomial.smul_eq_C_mul]
  exact Subring.mul_mem _ ⟨MvPolynomial.C ⟨_, hinv m⟩, MvPolynomial.map_C _ _⟩ (it m)

end specialized_series_coefficients

open specialized_series_coefficients in
theorem series_coefficients_specialize : specialized_series_coefficients := by
  intro F K _ _ _ _ 𝓑 y H q P z v S h_loc_10328 h_loc_15324 heval hcoeff has_deriv_at_radial_eval
  have h_mem_781 : ∀ a, ∀ f ∈ z.A, exists_integral_curve_on_compact P a f ∈ z.A := fun a f hf => (has_deriv_at_radial_eval ⟨f, hf⟩).choose a
  have h_loc_19365 : ∀ (f : P.L) (hf : f ∈ z.A),
      PowerSeries.derivative (R := AlgebraicClosure F) (S ⟨f, hf⟩) =
        ∑ a, PowerSeries.C (v a) * S ⟨_, h_mem_781 a f hf⟩ :=
    fun f hf => (has_deriv_at_radial_eval ⟨f, hf⟩).choose_spec
  have hx : ∀ j, ∀ f ∈ (q j).1,
      P.x (.inl j) f ∈ z.A ∧ z.val (P.x (.inl j) f) = value_1 (q j) f :=
    fun j f hf => heval.mem (.inl j) f hf
  have ht : ∀ j, 𝓑.t ∈ (q j).1 := fun j => ((h_loc_10328 j).2.2 𝓑.t (Or.inl rfl)).1
  have hs : ∀ j b, 𝓑.s b ∈ (q j).1 := fun j b =>
    mul_mem (pow_mem (ht j) _)
      ((h_loc_10328 j).2.2 (𝓑.dual b.1) (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  have log_height_nat_cast_le_finrank_mul : ∀ n : ℕ, (n : P.L) ∈ z.A ∧ z.val (n : P.L) = n := fun n => by
    have := heval.const (n : F)
    rwa [map_natCast] at this
  have h_loc_3722 : ∀ e,
      exists_local_derivation P e ∈ z.A ∧ z.val (exists_local_derivation P e) = ∏ j, ((e : F) - value_1 (q j) 𝓑.t) := fun e => by
    have hm : ∀ j ∈ Finset.univ, (e : P.L) - P.x (.inl j) 𝓑.t ∈ z.A := fun j _ =>
      z.A.sub_mem (log_height_nat_cast_le_finrank_mul e).1 (hx j _ (ht j)).1
    refine ⟨z.A.prod_mem hm, ?_⟩
    rw [exists_local_derivation, has_value_at_prod z _ _ hm]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [val_sub_1 z (log_height_nat_cast_le_finrank_mul e).1 (hx j _ (ht j)).1, (log_height_nat_cast_le_finrank_mul e).2, (hx j _ (ht j)).2]
  have h_loc_3417 : z.val (exists_local_derivation P 0) ≠ 0 := by
    rw [(h_loc_3722 0).2]
    exact Finset.prod_ne_zero_iff.2 fun j _ =>
      sub_ne_zero.2 (h_loc_15324.2.1 j 0 (Nat.zero_le _)).symm
  have h0 : exists_local_derivation P 0 ≠ 0 := fun h => h_loc_3417 (by rw [h, place_val_zero])
  have hquot : ∀ e, exists_local_derivation P e / exists_local_derivation P 0 ∈ z.A := fun e => by
    rw [div_eq_mul_inv]
    exact z.A.mul_mem (h_loc_3722 e).1 (heval.inv _ (h_loc_3722 0).1 h_loc_3417)
  have hinv : ∀ m : ℕ, ((m.factorial : P.L))⁻¹ ∈ z.A := fun m =>
    heval.inv _ (log_height_nat_cast_le_finrank_mul _).1 (by rw [(log_height_nat_cast_le_finrank_mul _).2]; exact_mod_cast Nat.factorial_ne_zero m)
  let ψ : ∀ j, (q j).1 →+* PowerSeries (AlgebraicClosure F) := fun j => S.comp
    { toFun := fun f => ⟨P.x (.inl j) f, (hx j f f.2).1⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp) }
  have hψ : ∀ j (f : (q j).1), ψ j f = S ⟨P.x (.inl j) f, (hx j f f.2).1⟩ := fun j f => rfl
  let u : 𝓑.sta_100 → PowerSeries (AlgebraicClosure F) := fun j => ψ j ⟨𝓑.t, ht j⟩
  let φ : ℕ → PowerSeries (AlgebraicClosure F) := fun e => S ⟨_, hquot e⟩
  set V : Matrix 𝓑.sta_100 𝓑.sta_100 P.L := Matrix.of fun j b => exi_110 P (.inl j) b with hV
  have dif_105 : V.det ≠ 0 := by
    let period_solution_locus : Matrix 𝓑.sta_100 𝓑.sta_100 z.A :=
      Matrix.of fun j b => ⟨P.x (.inl j) (𝓑.s b), (hx j _ (hs j b)).1⟩
    have e1 : V.det = z.A.subtype period_solution_locus.det := by
      rw [RingHom.map_det]
      rfl
    have e2 : z.φ period_solution_locus.det = (Matrix.of fun j b => value_1 (q j) (𝓑.s b)).det := by
      rw [RingHom.map_det]
      congr 1
      ext j b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, period_solution_locus]
      rw [← val_eq_hom_of_mem z, (hx j _ (hs j b)).2]
    intro h
    apply h_loc_15324.2.2
    rw [← e2, e1] at *
    have : period_solution_locus.det = 0 := by simpa using h
    rw [this, map_zero]
  have h_mem_1742 : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (Ne.isUnit dif_105)
  have h_loc_22426 : ∀ a j, exists_integral_curve_on_compact P a (P.x (.inl j) 𝓑.t) = V⁻¹ a j := fun a j => by
    rw [valued_polynomial_reduction.coordinate_derivation_apply_eq_inv_entry_mul, 𝓑.derivation_eq, map_one, mul_one]
  have hdu : ∀ j, PowerSeries.derivative (R := AlgebraicClosure F) (u j) =
      ∑ a, PowerSeries.C (v a) * S ⟨_, h_mem_781 a _ (hx j _ (ht j)).1⟩ := fun j => h_loc_19365 _ _
  refine ⟨ψ, u, φ, fun j h => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro j f
    rw [hψ, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hcoeff]
    have : transform_polynomial_atlas P (P.x (.inl j) f) 0 =
        MvPolynomial.map z.A.subtype (MvPolynomial.C ⟨_, (hx j f f.2).1⟩) := by
      simp [transform_polynomial_atlas]
    rw [this, projective_functional_map_subtype, MvPolynomial.map_C, MvPolynomial.aeval_C, ← val_eq_hom_of_mem z,
      (hx j f f.2).2]
  · intro j f h
    rw [hψ, hψ, h_loc_19365, hdu, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have : (⟨_, h_mem_781 a _ (hx j f f.2).1⟩ : z.A) =
        ⟨_, (hx j _ h).1⟩ * ⟨_, h_mem_781 a _ (hx j _ (ht j)).1⟩ := by
      apply Subtype.ext
      simp only [MulMemClass.coe_mul]
      rw [h_loc_22426, valued_polynomial_reduction.coordinate_derivation_apply_eq_inv_entry_mul, mul_comm]
    rw [this, map_mul]
    ring
  · intro b h
    have hsum : ∀ a,
        (∑ j, (⟨_, h_mem_781 a _ (hx j _ (ht j)).1⟩ : z.A) * ⟨_, (hx j _ (h j)).1⟩) =
          if a = b then 1 else 0 := by
      intro a
      apply Subtype.ext
      have : (V⁻¹ * V) a b = ∑ j, V⁻¹ a j * P.x (.inl j) (𝓑.s b) := by
        simp [Matrix.mul_apply, hV, exi_110]
      rw [h_mem_1742, Matrix.one_apply] at this
      push_cast
      simp only [h_loc_22426]
      rw [← this]
      split_ifs <;> rfl
    calc ∑ j, ψ j ⟨_, h j⟩ * PowerSeries.derivative (R := AlgebraicClosure F) (u j)
        = ∑ a, PowerSeries.C (v a) * S (∑ j,
            (⟨_, h_mem_781 a _ (hx j _ (ht j)).1⟩ : z.A) * ⟨_, (hx j _ (h j)).1⟩) := by
          simp_rw [hdu, Finset.mul_sum, map_sum, map_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hψ]
          ring
      _ = PowerSeries.C (v b) := by
          simp_rw [hsum, apply_ite S, map_one, map_zero, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · intro e _
    have hS : ∀ e, S ⟨_, (h_loc_3722 e).1⟩ =
        ∏ j, ((e : PowerSeries (AlgebraicClosure F)) - u j) := fun e => by
      have : (⟨_, (h_loc_3722 e).1⟩ : z.A) = ∏ j, ((e : z.A) - ⟨_, (hx j _ (ht j)).1⟩) := by
        apply Subtype.ext
        simp [exists_local_derivation]
      rw [this, map_prod]
      simp only [map_sub, map_natCast]
      rfl
    have h1 : ∏ j, -u j = S ⟨_, (h_loc_3722 0).1⟩ := by
      rw [hS]
      simp
    rw [h1, ← map_mul, ← hS]
    congr 1
    apply Subtype.ext
    exact div_mul_cancel₀ _ h0
  · intro e _ D
    rw [standard_monomial_polynomial_1, specialization_of_series_family z v _ (fun m => elimination_bound_of_support h_mem_781 hinv (hquot e) m)]
    congr 1
    funext m
    exact (hcoeff ⟨_, hquot e⟩ m).symm

end Corollaries_1.Curves_1
