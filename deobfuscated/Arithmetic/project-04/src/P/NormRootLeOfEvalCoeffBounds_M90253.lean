module

public import P.PairedCoordinateIndex_M97412

@[expose] public section

noncomputable section

namespace w_arith.V.SchemeSetting_1

open Polynomial NumberField Module Finset Real w_arith.V.EffectiveForm_1

private lemma norm_root_le_of_eval_coeff_bounds (f : ℤ[X]) (hf : f ≠ 0) {Y : ℝ} (hY : 0 ≤ Y)
    (hc : ∀ i, |(f.coeff i : ℝ)| ≤ Y) (z : ℂ) (hz : (f.map (Int.castRingHom ℂ)).IsRoot z) :
    ‖z‖ ≤ Y + 1 := by
  set p := f.map (Int.castRingHom ℂ) with hp
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hp0 : p ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hf
  have hlc : p.leadingCoeff = (f.leadingCoeff : ℂ) := by
    rw [hp, Polynomial.leadingCoeff_map_of_injective hinj]
    rfl
  have ha : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hf
  have h_mem_925 : 1 ≤ |(f.leadingCoeff : ℝ)| := by exact_mod_cast Int.one_le_abs ha
  have h := Polynomial.IsRoot.norm_lt_cauchyBound hp0 hz
  have hsup : (Finset.range p.natDegree).sup (fun j => ‖p.coeff j‖₊) ≤ Y.toNNReal := by
    refine Finset.sup_le fun j _ => ?_
    rw [Real.le_toNNReal_iff_coe_le hY, coe_nnnorm, hp, Polynomial.coeff_map, eq_intCast,
      Complex.norm_intCast]
    exact hc j
  have h_loc_2240 : (((Finset.range p.natDegree).sup (fun j => ‖p.coeff j‖₊) : NNReal) : ℝ) ≤ Y := by
    have := NNReal.coe_le_coe.2 hsup
    rwa [Real.coe_toNNReal _ hY] at this
  have hb : (Polynomial.cauchyBound p : ℝ) ≤ Y / |(f.leadingCoeff : ℝ)| + 1 := by
    unfold Polynomial.cauchyBound
    rw [NNReal.coe_add, NNReal.coe_div, coe_nnnorm, hlc, Complex.norm_intCast, NNReal.coe_one]
    gcongr
  have hY' : Y / |(f.leadingCoeff : ℝ)| ≤ Y := div_le_self hY h_mem_925
  have h2 := NNReal.coe_lt_coe.2 h
  rw [coe_nnnorm] at h2
  linarith

private lemma abs_discr_le_power_basis (K : Type*) [Field K] [NumberField K]
    (pb : PowerBasis ℚ K) (hgen : IsIntegral ℤ pb.gen) :
    |(discr K : ℚ)| ≤ |Algebra.discr ℚ pb.basis| := by
  classical
  set b := integralBasis K
  have hcard : Fintype.card (Fin pb.dim) = Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 K)) := by
    rw [Fintype.card_fin, ← pb.finrank, Module.finrank_eq_card_basis b]
  let e : Fin pb.dim ≃ Free.ChooseBasisIndex ℤ (𝓞 K) := Fintype.equivOfCardEq hcard
  let c := pb.basis.reindex e
  have hc : Algebra.discr ℚ c = Algebra.discr ℚ pb.basis := by
    rw [Basis.coe_reindex, Algebra.discr_reindex]
  let g : 𝓞 K := ⟨pb.gen, hgen⟩
  let P : Matrix (Free.ChooseBasisIndex ℤ (𝓞 K)) (Free.ChooseBasisIndex ℤ (𝓞 K)) ℤ :=
    fun i j => (RingOfIntegers.basis K).repr (g ^ (e.symm j : ℕ)) i
  have h_loc_10914 : ∀ i j, b.repr (c j) i = algebraMap ℤ ℚ (P i j) := by
    intro i j
    have hcj : c j = algebraMap (𝓞 K) K (g ^ (e.symm j : ℕ)) := by
      simp [c, g, PowerBasis.coe_basis]
      rfl
    rw [hcj, integralBasis_repr_apply]
  have weierstrass_root_parameters : (⇑c) = Matrix.vecMul (⇑b) ((P.map (algebraMap ℤ ℚ)).map (algebraMap ℚ K)) := by
    funext j
    conv_lhs => rw [← b.sum_repr (c j)]
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h_loc_10914, Algebra.smul_def, mul_comm]
  have key : Algebra.discr ℚ pb.basis = (algebraMap ℤ ℚ P.det) ^ 2 * (discr K : ℚ) := by
    rw [← hc, weierstrass_root_parameters, Algebra.discr_of_matrix_vecMul, coe_discr, RingHom.map_det,
      RingHom.mapMatrix_apply]
  have dif_105 : P.det ≠ 0 := by
    intro h0
    apply Algebra.discr_not_zero_of_basis ℚ pb.basis
    rw [key, h0]
    simp
  have h1 : (1 : ℚ) ≤ (algebraMap ℤ ℚ P.det) ^ 2 := by
    have int_109 : (1 : ℤ) ≤ P.det ^ 2 := by nlinarith [Int.one_le_abs dif_105, sq_abs P.det]
    rw [algebraMap_int_eq, eq_intCast]
    exact_mod_cast int_109
  rw [key, abs_mul, abs_of_nonneg (sq_nonneg (algebraMap ℤ ℚ P.det))]
  exact le_mul_of_one_le_left (abs_nonneg _) h1

private lemma abs_discriminant_le_house_pow (K : Type*) [Field K] [NumberField K]
    (pb : PowerBasis ℚ K) {B : ℝ} (hB : 1 ≤ B) (h : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ pb.gen‖ ≤ B) :
    |(Algebra.discr ℚ pb.basis : ℝ)| ≤ (2 * B) ^ (2 * pb.dim ^ 2) := by
  classical
  have hcard : Fintype.card (Fin pb.dim) = Fintype.card (K →ₐ[ℚ] ℂ) := by
    rw [Fintype.card_fin, AlgHom.card, pb.finrank]
  let e : Fin pb.dim ≃ (K →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq hcard
  have hd := Algebra.discr_powerBasis_eq_prod ℚ ℂ pb e
  have hnorm : |(Algebra.discr ℚ pb.basis : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.discr ℚ pb.basis)‖ := by
    rw [eq_ratCast, Complex.norm_ratCast]
  have h2B : 1 ≤ 2 * B := by linarith
  rw [hnorm, hd, norm_prod]
  calc ∏ i : Fin pb.dim, ‖∏ j ∈ Ioi i, (e j pb.gen - e i pb.gen) ^ 2‖
      ≤ ∏ _i : Fin pb.dim, (2 * B) ^ (2 * pb.dim) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
        rw [norm_prod]
        calc ∏ j ∈ Ioi i, ‖(e j pb.gen - e i pb.gen) ^ 2‖ ≤ ∏ _j ∈ Ioi i, (2 * B) ^ 2 := by
              refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
              rw [norm_pow]
              have hs : ‖e j pb.gen - e i pb.gen‖ ≤ 2 * B := by
                calc ‖e j pb.gen - e i pb.gen‖ ≤ ‖e j pb.gen‖ + ‖e i pb.gen‖ := norm_sub_le _ _
                  _ ≤ B + B := add_le_add (h _) (h _)
                  _ = 2 * B := by ring
              exact pow_le_pow_left₀ (norm_nonneg _) hs 2
          _ = (2 * B) ^ (2 * #(Ioi i)) := by rw [prod_const, ← pow_mul]
          _ ≤ (2 * B) ^ (2 * pb.dim) := by
              refine pow_le_pow_right₀ h2B ?_
              have := (Finset.card_le_univ (Ioi i)).trans_eq (Fintype.card_fin pb.dim)
              omega
    _ = (2 * B) ^ (2 * pb.dim ^ 2) := by
        rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
        ring_nf

private lemma univariate_degree_and_coeff_bounds {g : ℕ} {H : MvPolynomial Unit ℤ} (hH : Bounded_1 g H) :
    (MvPolynomial.uniqueAlgEquiv ℤ Unit H).natDegree ≤ g ∧
      ∀ i, |((MvPolynomial.uniqueAlgEquiv ℤ Unit H).coeff i : ℝ)| ≤ 2 ^ g := by
  obtain ⟨exists_weighted_homogeneous_monic_relation, hsum⟩ := hH
  refine ⟨?_, fun i => ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [MvPolynomial.coeff_uniqueAlgEquiv]
    by_contra h
    have hmem : Finsupp.single default n ∈ H.support := MvPolynomial.mem_support_iff.2 h
    have hle := MvPolynomial.le_totalDegree hmem
    rw [Finsupp.sum_single_index rfl] at hle
    have : (n : WithBot ℕ) ≤ g := by exact_mod_cast hle.trans exists_weighted_homogeneous_monic_relation
    exact absurd hn (not_lt.2 (by exact_mod_cast this))
  · rw [MvPolynomial.coeff_uniqueAlgEquiv]
    have hz : (H.coeff (Finsupp.single default i)).natAbs ≤ 2 ^ g := by
      by_cases hm : Finsupp.single default i ∈ H.support
      · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs)
          (fun _ _ => Nat.zero_le _) hm).trans hsum
      · rw [MvPolynomial.notMem_support_iff.1 hm]
        simp
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast hz

private lemma mem_adjoin_of_coe_mem {k : Type} [Field k] (θ x : 𝓞 k)
    (hx : (x : k) ∈ Algebra.adjoin ℤ {(θ : k)}) : x ∈ Algebra.adjoin ℤ {θ} := by
  let f : 𝓞 k →ₐ[ℤ] k := (Algebra.ofId (𝓞 k) k).restrictScalars ℤ
  have h := Algebra.adjoin_image ℤ f {θ}
  rw [Set.image_singleton] at h
  have hx' : f x ∈ (Algebra.adjoin ℤ {θ}).map f := by
    rw [← h]
    exact hx
  obtain ⟨y, hy, hyx⟩ := Subalgebra.mem_map.1 hx'
  have hxy : y = x := RingOfIntegers.coe_injective hyx
  exact hxy ▸ hy

private lemma dvd_nat_abs_cast_of_dvd_int_cast {S : Type*} [CommRing S] {a : S} {z : ℤ} (h : a ∣ (z : S)) :
    a ∣ ((z.natAbs : ℕ) : S) := by
  rw [← Int.cast_natCast, Int.natCast_natAbs]
  rcases abs_choice z with h' | h'
  · rwa [h']
  · rw [h', Int.cast_neg]
    exact (dvd_neg).2 h

private lemma nat_abs_mul_mem_of_int_mul_mem {S : Type*} [CommRing S] (T : Subalgebra ℤ S) {z : ℤ} {c : S}
    (h : (z : S) * c ∈ T) : ((z.natAbs : ℕ) : S) * c ∈ T := by
  rw [← Int.cast_natCast, Int.natCast_natAbs]
  rcases abs_choice z with h' | h'
  · rwa [h']
  · rw [h', Int.cast_neg, neg_mul]
    exact neg_mem h

private lemma exponential_cube_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    2 ^ (3 * (g + 2) ^ 3) ≤ G' g := by
  obtain ⟨⟨-, hG⟩, hG'⟩ := hL
  have hle : ∀ b, b + 2 ≤ G b := fun b => (Nat.le_self_pow (by omega) (b + 2)).trans (hG b)
  have htwo : ∀ b, 2 ^ b ≤ G b := fun b =>
    ((Nat.pow_le_pow_left (by omega : 2 ≤ b + 2) b).trans
      (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG b)
  have h_loc_11490 : ∀ m b, b ≤ G^[m] b := by
    intro m
    induction m with
    | zero => intro b; rfl
    | succ m ih =>
      intro b
      rw [Function.iterate_succ_apply']
      have := hle (G^[m] b)
      have := ih b
      omega
  have hlo_102 : 3 * (g + 2) ^ 3 ≤ G (G g) := by
    have hx : g + 4 ≤ G g + 2 := by have := hle g; omega
    calc 3 * (g + 2) ^ 3 ≤ (G g + 2) * (G g + 2) ^ 3 :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 3)
      _ = (G g + 2) ^ 4 := by ring
      _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G (G g) := hG _
  calc 2 ^ (3 * (g + 2) ^ 3) ≤ 2 ^ G (G g) := Nat.pow_le_pow_right (by norm_num) hlo_102
    _ ≤ G (G (G g)) := htwo _
    _ = G^[3] g := rfl
    _ ≤ G^[96] (G^[3] g) := h_loc_11490 _ _
    _ = G^[99] g := (Function.iterate_add_apply G 96 3 g).symm
    _ ≤ G' g := hG' g

theorem number_field_intermediate_field_condition : field_extension_height_condition := by
  intro G G' hL g k _ _ θ h_ne_zero_1249 hgen h_loc_16384
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_arg_3642⟩ := h_loc_16384
  set f : ℤ[X] := MvPolynomial.uniqueAlgEquiv ℤ Unit H with h_arg_5757
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rw [h_arg_5757, ne_eq, map_eq_zero_iff _ (MvPolynomial.uniqueAlgEquiv ℤ Unit).injective]
    exact h_ne_zero_173
  obtain ⟨h_loc_13924, hfc⟩ := univariate_degree_and_coeff_bounds h_loc_24104
  have scaled_root_bound : aeval (θ : k) f = 0 := by
    have h : Polynomial.eval₂ (algebraMap ℤ k) (θ : k) f =
        MvPolynomial.eval₂ (algebraMap ℤ k) (fun _ : Unit => (θ : k)) H :=
      MvPolynomial.eval₂_uniqueAlgEquiv (f := H) (φ := algebraMap ℤ k) (a := fun _ => (θ : k))
    rw [Polynomial.aeval_def, h, ← MvPolynomial.aeval_def]
    exact h_arg_3642
  have h_loc_8404 : IsIntegral ℚ (θ : k) := .of_finite ℚ _
  have h_loc_12093 : IsIntegral ℤ (θ : k) := RingOfIntegers.isIntegral_coe θ
  have h_le_7363 : (θ : k) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 h_ne_zero_1249
  have hadj : Algebra.adjoin ℚ {(θ : k)} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_loc_8404.isAlgebraic, hgen,
      IntermediateField.top_toSubalgebra]
  have hn : finrank ℚ k ≤ g := by
    have h1 := IntermediateField.adjoin.finrank h_loc_8404
    rw [hgen, IntermediateField.finrank_top'] at h1
    rw [h1]
    have h_ne_158 : f.map (algebraMap ℤ ℚ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 eq_zero_of_rat_mul_integral
    have hdvd : minpoly ℚ (θ : k) ∣ f.map (algebraMap ℤ ℚ) :=
      minpoly.dvd ℚ _ (by rw [aeval_map_algebraMap, scaled_root_bound])
    exact (natDegree_le_of_dvd hdvd h_ne_158).trans (natDegree_map_le.trans h_loc_13924)
  set B : ℝ := 2 ^ g + 1 with hB
  have h_le_7371 : (0 : ℝ) ≤ 2 ^ g := by positivity
  have hB1 : 1 ≤ B := by linarith
  have hconj : ∀ φ : k →+* ℂ, ‖φ (θ : k)‖ ≤ B := by
    intro φ
    have h0 : aeval (φ (θ : k)) f = 0 := by
      have := Polynomial.aeval_algHom_apply φ.toIntAlgHom (θ : k) f
      rw [scaled_root_bound, map_zero] at this
      simpa using this
    have hz : (f.map (Int.castRingHom ℂ)).IsRoot (φ (θ : k)) := by
      rw [IsRoot.def, eval_map, ← algebraMap_int_eq, ← aeval_def, h0]
    exact norm_root_le_of_eval_coeff_bounds f eq_zero_of_rat_mul_integral h_le_7371 hfc _ hz
  let pb := PowerBasis.ofAdjoinEqTop h_loc_8404 hadj
  have h_loc_22097 : pb.gen = (θ : k) := rfl
  have hdim : pb.dim = finrank ℚ k := pb.finrank.symm
  have h_loc_10607 := abs_discr_le_power_basis k pb (by rw [h_loc_22097]; exact h_loc_12093)
  have h_loc_22750 := abs_discriminant_le_house_pow k pb hB1 (fun σ => hconj σ)
  have h_loc_4460 : IsIntegral ℤ (Algebra.discr ℚ pb.basis) :=
    Algebra.discr_isIntegral ℚ fun i => by rw [PowerBasis.coe_basis]; exact h_loc_12093.pow _
  obtain ⟨d, hd⟩ := IsIntegrallyClosed.isIntegral_iff.1 h_loc_4460
  have hd' : (d : ℚ) = Algebra.discr ℚ pb.basis := by simpa using hd
  have h_ne_zero_1276 : d ≠ 0 := by
    intro h
    apply Algebra.discr_not_zero_of_basis ℚ pb.basis
    rw [← hd', h]
    simp
  have hdk : |discr k| ≤ |d| := by
    rw [← hd'] at h_loc_10607
    exact_mod_cast h_loc_10607
  have hdR : |(d : ℝ)| ≤ (2 * B) ^ (2 * finrank ℚ k ^ 2) := by
    have hc : ((d : ℚ) : ℝ) = (d : ℝ) := Rat.cast_intCast d
    rw [← hc, hd', ← hdim]
    exact h_loc_22750
  set n₀ : ℤ := Algebra.intNorm ℤ (𝓞 k) θ with hn₀
  have h_loc_4912 : algebraMap ℤ ℚ n₀ = Algebra.norm ℚ (θ : k) := Algebra.algebraMap_intNorm (L := k) θ
  have h_loc_24650 : algebraMap ℚ ℂ (Algebra.norm ℚ (θ : k)) = ∏ σ : k →ₐ[ℚ] ℂ, σ (θ : k) :=
    Algebra.norm_eq_prod_embeddings ℚ ℂ _
  have h_loc_10421 : |(n₀ : ℝ)| ≤ B ^ finrank ℚ k := by
    have h1 : |(n₀ : ℝ)| = ‖∏ σ : k →ₐ[ℚ] ℂ, σ (θ : k)‖ := by
      rw [← h_loc_24650, ← h_loc_4912]
      simp
    rw [h1, norm_prod]
    calc ∏ σ : k →ₐ[ℚ] ℂ, ‖σ (θ : k)‖ ≤ ∏ _σ : k →ₐ[ℚ] ℂ, B :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun σ _ => hconj σ
      _ = B ^ finrank ℚ k := by rw [prod_const, card_univ, AlgHom.card]
  have h_ne_zero_764 : n₀ ≠ 0 := by
    intro h
    have : Algebra.norm ℚ (θ : k) = 0 := by rw [← h_loc_4912, h, map_zero]
    exact Algebra.norm_ne_zero_iff.2 h_le_7363 this
  have h_loc_741 : θ ∣ algebraMap ℤ (𝓞 k) n₀ := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 k) θ
  set A : ℝ := 2 ^ (g + 2) with hA
  set T : ℝ := 2 ^ (3 * (g + 2) ^ 3) with hT
  have hle_120 : T ≤ (G' g : ℝ) := by
    have h := exponential_cube_le_lift hL g
    rw [hT]
    exact_mod_cast h
  have hA1 : 1 ≤ A := one_le_pow₀ (by norm_num)
  have hBA : 2 * B ≤ A := by
    have h2 : (2 : ℝ) ≤ 2 ^ (g + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (g + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [hB, hA, pow_succ, pow_succ] at *
    nlinarith
  have hgA : (g : ℝ) ≤ A := by
    have h1 : (g : ℝ) ≤ 2 ^ g := by exact_mod_cast (Nat.lt_two_pow_self).le
    exact h1.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have h_le_675 : ∀ j, j ≤ 3 * (g + 2) ^ 2 → A ^ j ≤ T := by
    intro j hj
    calc A ^ j ≤ A ^ (3 * (g + 2) ^ 2) := pow_le_pow_right₀ hA1 hj
      _ = T := by rw [hA, hT, ← pow_mul]; congr 1; ring
  have hnR : (finrank ℚ k : ℝ) ≤ g := by exact_mod_cast hn
  have hn2 : 2 * finrank ℚ k ^ 2 ≤ 3 * (g + 2) ^ 2 := by nlinarith
  have h_le_8736 : B ≤ A := by linarith
  have h_loc_24193 : |(d : ℝ)| ≤ T :=
    hdR.trans ((pow_le_pow_left₀ (by linarith) hBA _).trans (h_le_675 _ hn2))
  have h_loc_8121 : |(n₀ : ℝ)| ≤ A ^ finrank ℚ k :=
    h_loc_10421.trans (pow_le_pow_left₀ (by linarith) h_le_8736 _)
  have h_le_1245 : |(d : ℝ)| ≤ A ^ (2 * finrank ℚ k ^ 2) :=
    hdR.trans (pow_le_pow_left₀ (by linarith) hBA _)
  refine ⟨hn, ?_, ?_, (n₀ * d).natAbs, Int.natAbs_pos.2 (mul_ne_zero h_ne_zero_764 h_ne_zero_1276), ?_, ?_, ?_⟩
  · have h1 : ((|discr k| : ℤ) : ℝ) ≤ (G' g : ℝ) := by
      have : ((|discr k| : ℤ) : ℝ) ≤ |(d : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast hdk
      exact this.trans (h_loc_24193.trans hle_120)
    exact_mod_cast h1
  · rw [NumberField.logHeight₁_eq]
    have hfin : ∀ w : FinitePlace k, log⁺ (w (θ : k)) = 0 := by
      intro w
      rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg _ _),
        ← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one k (FinitePlace.maximalIdeal w) θ
    rw [finsum_eq_zero_of_forall_eq_zero hfin, add_zero]
    calc ∑ v : InfinitePlace k, (v.mult : ℝ) * log⁺ (v (θ : k))
        ≤ ∑ v : InfinitePlace k, (v.mult : ℝ) * B := by
          gcongr with v
          refine (posLog_le_abs _).trans ?_
          rw [abs_of_nonneg (apply_nonneg _ _), ← InfinitePlace.norm_embedding_eq]
          exact hconj _
      _ = (finrank ℚ k : ℝ) * B := by
          rw [← Finset.sum_mul, ← InfinitePlace.sum_mult_eq]
          push_cast
          rfl
      _ ≤ A * A := mul_le_mul (hnR.trans hgA) h_le_8736 (by linarith) (by linarith)
      _ = A ^ 2 := by ring
      _ ≤ T := h_le_675 _ (by nlinarith)
      _ ≤ G' g := hle_120
  · have h1 : (((n₀ * d).natAbs : ℕ) : ℝ) ≤ (G' g : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_mul, abs_mul]
      calc |(n₀ : ℝ)| * |(d : ℝ)| ≤ A ^ finrank ℚ k * A ^ (2 * finrank ℚ k ^ 2) :=
            mul_le_mul h_loc_8121 h_le_1245 (abs_nonneg _) (by positivity)
        _ = A ^ (finrank ℚ k + 2 * finrank ℚ k ^ 2) := (pow_add _ _ _).symm
        _ ≤ T := h_le_675 _ (by nlinarith)
        _ ≤ G' g := hle_120
    exact_mod_cast h1
  · refine dvd_nat_abs_cast_of_dvd_int_cast ?_
    rw [Int.cast_mul]
    refine Dvd.dvd.mul_right ?_ _
    rwa [algebraMap_int_eq, eq_intCast] at h_loc_741
  · intro c
    refine nat_abs_mul_mem_of_int_mul_mem _ (mem_adjoin_of_coe_mem θ _ ?_)
    have h := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B := pb) h_loc_12093
      (RingOfIntegers.isIntegral_coe c)
    rw [← hd', h_loc_22097, Algebra.smul_def, map_intCast] at h
    have h2 : (n₀ : k) * ((d : k) * (c : k)) ∈ Algebra.adjoin ℤ {(θ : k)} :=
      Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ n₀) h
    have h3 : algebraMap (𝓞 k) k (((n₀ * d : ℤ) : 𝓞 k) * c) =
        (n₀ : k) * ((d : k) * algebraMap (𝓞 k) k c) := by
      rw [map_mul, map_intCast]
      push_cast
      ring
    rw [← h3] at h2
    exact h2

end w_arith.V.SchemeSetting_1
