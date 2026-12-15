import P.SlopeComparisonHypotheses_M58392

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace field_condition_of_dedekind_domain

open Polynomial

theorem closure_pair_le_regular_closure {R K : Type} [CommRing R] [Field K] [Algebra R K] (W : ValuationSubring K)
    (hR : ∀ r, algebraMap R K r ∈ W) {φ : K} (hφ : φ ∈ W) {f : K} (hf : f ∈ exists_seq_lift_with_algebraic_extension R φ) :
    f ∈ W := by
  have hS' : ∀ s ∈ Algebra.adjoin R {φ}, s ∈ W := by
    intro s hs
    induction hs using Algebra.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact hφ
    | algebraMap r => exact hR r
    | add x y _ _ hx hy => exact W.add_mem _ _ hx hy
    | mul x y _ _ hx hy => exact W.mul_mem _ _ hx hy
  have hS : ∀ s : Algebra.adjoin R {φ}, (s : K) ∈ W := fun s => hS' s.1 s.2
  have hint : IsIntegral (Algebra.adjoin R {φ}) f := hf
  obtain ⟨p, hp, exi_115⟩ := hint
  let g : Algebra.adjoin R {φ} →+* W :=
    { toFun := fun s => ⟨s, hS s⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hW : IsIntegral W f := by
    refine ⟨p.map g, hp.map g, ?_⟩
    rw [eval₂_map]
    exact exi_115
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hW
  rw [← hy]
  exact y.2

theorem mem_residue_set_of_plane_le {R K : Type} [CommRing R] [Field K] [Algebra R K] (t : K) : t ∈ exists_seq_lift_with_algebraic_extension R t := by
  show IsIntegral (Algebra.adjoin R {t}) t
  have : t = algebraMap (Algebra.adjoin R {t}) K ⟨t, Algebra.subset_adjoin rfl⟩ := rfl
  rw [this]
  exact isIntegral_algebraMap

theorem valuation_aeval_lt_one_iff_mem_span {K : Type} [Field K] (W : ValuationSubring K) {f : K} (hf : f ≠ 0) :
    W.valuation f < 1 ↔ f⁻¹ ∉ W := by
  rw [← W.valuation_le_one_iff, map_inv₀, not_le]
  have h0 : 0 < W.valuation f := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hf)
  rw [one_lt_inv₀ h0]

theorem valuation_of_nonzero_constant_coeff {K : Type} [Field K] (W : ValuationSubring K) {f : K} (hf : f ≠ 0)
    (h1 : f ∈ W) (h2 : f⁻¹ ∈ W) : W.valuation f = 1 := by
  refine le_antisymm ((W.valuation_le_one_iff f).mpr h1) ?_
  have h := (W.valuation_le_one_iff _).mpr h2
  rw [map_inv₀] at h
  have h0 : 0 < W.valuation f := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hf)
  exact (inv_le_one₀ h0).mp h

theorem exists_valuation_center_2 {R K : Type} [CommRing R] [Field K] [Algebra R K] (A : Subalgebra R K)
    (W : ValuationSubring K) (h : ∀ f ∈ A, f ∈ W) :
    ∃ p : PrimeSpectrum A, ∀ f : A, f ∈ p.asIdeal ↔ W.valuation f.1 < 1 := by
  let g : A →+* W :=
    { toFun := fun f => ⟨f.1, h f.1 f.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine ⟨⟨Ideal.comap g (IsLocalRing.maximalIdeal W), inferInstance⟩, fun f => ?_⟩
  exact W.valuation_lt_one_iff (g f)

theorem order_map_inv_1 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] LaurentSeries k)
    {f : K} (hf : f ≠ 0) : (j f⁻¹).order = -(j f).order := by
  have h1 : j f ≠ 0 := (map_ne_zero j).mpr hf
  have h2 : j f⁻¹ ≠ 0 := (map_ne_zero j).mpr (inv_ne_zero hf)
  have h := HahnSeries.order_mul h1 h2
  rw [← map_mul, mul_inv_cancel₀ hf, map_one, HahnSeries.order_one] at h
  omega

end field_condition_of_dedekind_domain

open field_condition_of_dedekind_domain in
theorem field_condition_of_dedekind_domain : field_extension_condition_26 := by
  intro hB h_loc_22387 h_loc_20812 hne_107 hV h_loc_3028 h_loc_7162 hGE F _ _ P w O j hO hj hW
  obtain ⟨V, φ, hfoc, J, blo_104, hfin, hunr⟩ := hW
  obtain ⟨h_le_267, hoff, h_loc_11950⟩ := hfoc
  have h_loc_17933 := hB.words' F P.C
  have hgen : rational_bivariate_degree_condition F P.C.field P.C.prime_matrix_condition_of_siegel_geometry := h_loc_17933.2.2.1
  have ht : ∃ t, (j t).order = 1 := hj.1
  have h_le_170 : (φ : P.C.field) ≠ 0 := by
    intro h; rw [h, map_zero, HahnSeries.order_zero] at h_loc_11950; exact lt_irrefl _ h_loc_11950
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (j φ).order = -(n : ℤ) := ⟨(-(j φ).order).toNat, by omega⟩
  obtain ⟨trace_bound_of_entry_bounds, -, h_arg_14664⟩ := h_loc_22387 F P.C.field P.C.prime_matrix_condition_of_siegel_geometry j hgen ht φ n hoff hn (by omega)
  obtain ⟨G⟩ := hB.pole_bound_data (↥O) P.C.field φ h_le_170
  have galois_compatibility_of_surjective_hom := h_loc_20812 F P.C.field P.C.prime_matrix_condition_of_siegel_geometry w O j hO hgen ht V φ h_le_267
  obtain ⟨hpr, eval2_smul_of_is_homogeneous⟩ := hB.valuation_geometry_data (↥O) P.C.field φ G h_le_170
  have h_loc_804 := hpr fun ψ h => (galois_compatibility_of_surjective_hom ψ h).2
  have h_loc_15878 := eval2_smul_of_is_homogeneous fun ψ h => (galois_compatibility_of_surjective_hom ψ h).1
  obtain ⟨i, hpb, hgi⟩ := h_loc_3028 F P.C O φ G trace_bound_of_entry_bounds
  obtain ⟨h_arg_6186, -, eval_weighted_homogeneous_smul_1, s, hs⟩ :=
    hne_107 F P.C.field P.C.prime_matrix_condition_of_siegel_geometry w O j hO hgen ht V φ ⟨h_le_267, hoff, h_loc_11950⟩
  obtain ⟨h_loc_8341, e, he⟩ := hB.dedekind_domain_data_1 F P.C
  have h_loc_4569 : ∀ (y : P.C.X) (W : ValuationSubring P.C.field), W.toSubring = localRing_1 y →
      W = (e y).1 := fun y W h => ValuationSubring.toSubring_injective (h.trans (he y).1.symm)
  have aev_102 : ∀ (a : O) (f : P.C.field), (a • f : P.C.field) = algebraMap F P.C.field a * f :=
    fun a f => rfl
  have hvc : ∀ (y : P.C.X) (a : F), a ≠ 0 → (e y).1.valuation (algebraMap F P.C.field a) = 1 :=
    fun y a ha => valuation_of_nonzero_constant_coeff _ ((map_ne_zero _).mpr ha) ((e y).2 a)
      (by rw [← map_inv₀]; exact (e y).2 _)
  have het : Algebra.Etale O (exists_seq_lift_with_algebraic_extension O (φ : P.C.field) ⧸ J) := by
    have h_loc_20120 : Submodule.torsion O (exists_seq_lift_with_algebraic_extension O (φ : P.C.field) ⧸ J) = ⊥ := by
      rw [eq_bot_iff]
      rintro m ⟨⟨a, ha⟩, hm⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective m
      rw [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem, blo_104]
      have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
      have hab : a • b ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]; exact hm
      rw [blo_104] at hab
      intro Q hQ
      have h := hab Q hQ
      obtain ⟨y, -, hy⟩ := hQ
      rw [h_loc_4569 y Q hy] at h ⊢
      have h2 : ((a • b : exists_seq_lift_with_algebraic_extension O (φ : P.C.field)) : P.C.field) = algebraMap F P.C.field a * b :=
        rfl
      rw [h2, map_mul, hvc y a (by simpa using ha0), one_mul] at h
      exact h
    have : Module.Flat O (exists_seq_lift_with_algebraic_extension O (φ : P.C.field) ⧸ J) :=
      Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr h_loc_20120
    have : Module.Free O (exists_seq_lift_with_algebraic_extension O (φ : P.C.field) ⧸ J) := Module.free_of_flat_of_isLocalRing
    have : Module.FinitePresentation O (exists_seq_lift_with_algebraic_extension O (φ : P.C.field) ⧸ J) :=
      Module.finitePresentation_of_projective _ _
    exact Algebra.Etale.of_formallyUnramified_of_flat
  have hs0 : ∀ b : exists_seq_lift_with_algebraic_extension O (φ : P.C.field)⁻¹, b.1 = (φ : P.C.field)⁻¹ → s b = 0 := by
    intro b hb
    have h0 : (j (φ : P.C.field)⁻¹).coeff 0 = 0 := by
      apply HahnSeries.coeff_eq_zero_of_lt_order
      rw [order_map_inv_1 j h_le_170]
      omega
    apply Subtype.ext
    rw [(hs b).2, hb, h0]
    rfl
  obtain ⟨Z, z, hz, hzt, int_109⟩ := hGE O P.C.field φ G J s h_le_170 hfin het hs0
  refine ⟨G.X, Z, G.t, i, z, h_loc_15878, h_loc_804, hpb, hz, hzt, ?_⟩
  set K := P.C.field with h_loc_10744
  have hx : ∀ f, f ∈ (e P.x.exists_balanced_affine_rescaling).1 ↔ 0 ≤ (j f).order := fun f =>
    ((hj.2 f).trans (by rw [← (he P.x.exists_balanced_affine_rescaling).1]; exact Iff.rfl)).symm
  have h_loc_24491 : ∀ (y : P.C.X) (r : O), algebraMap O K r ∈ (e y).1 := fun y r => (e y).2 (r : F)
  have h_loc_23921 := hB.absolute_value_extension_laws F K P.C.prime_matrix_condition_of_siegel_geometry j hgen ht
  have h_loc_24338 : ∀ y : P.C.X, (∀ f ∈ (e y).1, 0 ≤ (j f).order) → y = P.x.exists_balanced_affine_rescaling := by
    intro y hy
    apply e.injective
    apply Subtype.ext
    apply le_antisymm
    · intro f hf; exact (hx f).mpr (hy f hf)
    · intro f hf; exact h_loc_23921.2 (e y).1 (e y).2 hy f ((hx f).mp hf)
  have h_loc_4094 : ∀ y : P.C.X, y ≠ P.x.exists_balanced_affine_rescaling → (φ : K) ∈ (e y).1 := by
    intro y hy
    apply hoff (e y).1 (e y).2
    by_contra hc
    exact hy (h_loc_24338 y fun f hf => not_lt.mp fun h => hc ⟨f, hf, h⟩)
  ext y
  simp only [Set.mem_preimage, Set.mem_insert_iff, Finset.mem_coe]
  rw [int_109]
  have hgp := h_loc_7162 F P.C O φ G i hpb.w hgi y (e y).1 (he y).1
  constructor
  · rintro (⟨p, h_prime_5, hyp⟩ | ⟨p, commuting_matrix_polynomial_relation, hyp⟩)
    · right
      obtain ⟨h_loc_13066, hpW⟩ := (hgp.1 p).mp hyp
      have hq : ∀ y' ∈ P.Δ, ∃ q : Ideal (exists_seq_lift_with_algebraic_extension O (φ : K)),
          ∀ f, f ∈ q ↔ (e y').1.valuation f.1 < 1 := by
        intro y' hy'
        obtain ⟨q, hq⟩ := exists_valuation_center_2 _ _
          (fun f hf => closure_pair_le_regular_closure _ (h_loc_24491 y') (h_loc_4094 y' (fun h => P.off (h ▸ hy'))) hf)
        exact ⟨q.asIdeal, hq⟩
      choose! q hq using hq
      have hinf : P.Δ.inf q ≤ p.asIdeal := by
        refine le_trans ?_ h_prime_5
        intro f hf
        rw [Submodule.mem_finsetInf] at hf
        rw [blo_104]
        rintro Q ⟨y', hy', hQ⟩
        rw [h_loc_4569 y' Q hQ]
        exact (hq y' hy' f).mp (hf y' hy')
      obtain ⟨y', hy', hqp⟩ := (Ideal.IsPrime.inf_le' p.isPrime).mp hinf
      have hne' : y' ≠ P.x.exists_balanced_affine_rescaling := fun h => P.off (h ▸ hy')
      have hφ' := h_loc_4094 y' hne'
      have hfd := (hB.finite_index_condition_42 F K h_loc_8341).1 φ trace_bound_of_entry_bounds
      obtain ⟨-, h_loc_9556, hden, -, -⟩ := hB.closure F K φ trace_bound_of_entry_bounds hfd
      have h_loc_8262 : IsDedekindDomain (exists_seq_lift_with_algebraic_extension F (φ : K)).toSubring := h_loc_9556
      have h_loc_6525 : IsFractionRing (exists_seq_lift_with_algebraic_extension F (φ : K)).toSubring K := by
        refine IsFractionRing.of_field _ K fun z => ?_
        obtain ⟨c, hc, hc0, hcz⟩ := hden z
        have h_loc_24499 : c ∈ exists_seq_lift_with_algebraic_extension F (φ : K) := by
          show IsIntegral (Algebra.adjoin F {(φ : K)}) c
          have : c = algebraMap (Algebra.adjoin F {(φ : K)}) K ⟨c, hc⟩ := rfl
          rw [this]
          exact isIntegral_algebraMap
        refine ⟨⟨c * z, hcz⟩, ⟨c, h_loc_24499⟩, ?_⟩
        show z = c * z / c
        exact (mul_div_cancel_left₀ z hc0).symm
      have h_loc_20065 := (hB.dedekind_condition_7 K (exists_seq_lift_with_algebraic_extension F (φ : K)).toSubring h_loc_8262 h_loc_6525).2.2
      have h_le_4083 : ((exists_seq_lift_with_algebraic_extension F (φ : K)).toSubring : Set K) ⊆ (e y).1 :=
        fun f hf => closure_pair_le_regular_closure _ (e y).2 h_loc_13066 hf
      have h_loc_11241 : ((exists_seq_lift_with_algebraic_extension F (φ : K)).toSubring : Set K) ⊆ (e y').1 :=
        fun f hf => closure_pair_le_regular_closure _ (e y').2 hφ' hf
      have hle : (e y).1 ≤ (e y').1 := by
        intro f hf
        obtain ⟨t, htA, mem_base_of_mem_dvr_localizations, htf⟩ := (h_loc_20065 (e y).1 h_le_4083).1 f hf
        obtain ⟨a, ha0, hat⟩ := eval_weighted_homogeneous_smul_1 t htA
        have h_loc_12293 : (a : F) ≠ 0 := by simpa using ha0
        have hnot : ¬ (e y').1.valuation (a • t) < 1 := by
          intro hlt
          have h3 := (hpW _).mp (hqp ((hq y' hy' ⟨_, hat⟩).mpr hlt))
          change (e y).1.valuation (a • t) < 1 at h3
          rw [aev_102, map_mul, hvc y _ h_loc_12293, one_mul, mem_base_of_mem_dvr_localizations] at h3
          exact lt_irrefl _ h3
        rw [aev_102, map_mul, hvc y' _ h_loc_12293, one_mul] at hnot
        have exc_101 : t ≠ 0 := by rintro rfl; simp at mem_base_of_mem_dvr_localizations
        have h_mem_254 : t ∈ (e y').1 := h_loc_11241 htA
        have h_loc_21032 : (e y').1.valuation t = 1 :=
          le_antisymm (((e y').1.valuation_le_one_iff _).mpr h_mem_254) (not_lt.mp hnot)
        have hf' : f = t⁻¹ * (t * f) := by field_simp
        show f ∈ (e y').1
        rw [← ValuationSubring.valuation_le_one_iff, hf', map_mul, map_inv₀, h_loc_21032, inv_one,
          one_mul, ValuationSubring.valuation_le_one_iff]
        exact h_loc_11241 htf
      have h_ne_177 : (e y').1 ≠ ⊤ := ((hV F P.C y' (e y').1 (he y').1).2.1).mp (P.closed y' hy')
      have h_loc_8593 : (e y).1 ≠ ⊤ := fun h => h_ne_177 (top_le_iff.mp (h ▸ hle))
      have co_mul_vec_eq_map_of_real_mul_vec := ((h_loc_20065 (e y).1 h_le_4083).2 h_loc_8593).2
      have h_loc_295 : (e y).1 = (e y').1 := by
        by_contra hneq
        exact h_ne_177 (co_mul_vec_eq_map_of_real_mul_vec.2 _ (lt_of_le_of_ne hle hneq))
      rw [e.injective (Subtype.ext h_loc_295)]
      exact hy'
    · left
      obtain ⟨h_loc_13066, hpW⟩ := (hgp.2 p).mp hyp
      by_contra eva_108
      have hb : (φ : K)⁻¹ ∈ exists_seq_lift_with_algebraic_extension O (φ : K)⁻¹ := mem_residue_set_of_plane_le _
      have h1 := (hpW ⟨_, hb⟩).mp (commuting_matrix_polynomial_relation (hs0 ⟨_, hb⟩ rfl))
      rw [valuation_aeval_lt_one_iff_mem_span _ (inv_ne_zero h_le_170), inv_inv] at h1
      exact h1 (h_loc_4094 y eva_108)
  · rintro (rfl | hy)
    · right
      have hinv : (φ : K)⁻¹ ∈ (e P.x.exists_balanced_affine_rescaling).1 := by
        rw [hx, order_map_inv_1 j h_le_170]; omega
      obtain ⟨p, hp⟩ := exists_valuation_center_2 _ _ (fun f hf => closure_pair_le_regular_closure _ (h_loc_24491 _) hinv hf)
      refine ⟨p, ?_, (hgp.2 p).mpr ⟨hinv, hp⟩⟩
      intro b hb
      rw [hp]
      rw [RingHom.mem_ker] at hb
      have h0 := (hs b).2
      rw [hb] at h0
      by_cases analytic_polynomial_condition_of_special_linear : (b : K) = 0
      · rw [analytic_polynomial_condition_of_special_linear, map_zero]; exact zero_lt_one
      rw [valuation_aeval_lt_one_iff_mem_span _ analytic_polynomial_condition_of_special_linear, hx, order_map_inv_1 j analytic_polynomial_condition_of_special_linear, not_le, neg_lt_zero]
      rcases (hs b).1.lt_or_eq with h | h
      · exact h
      · exfalso
        have h_loc_6251 : j b ≠ 0 := (map_ne_zero j).mpr analytic_polynomial_condition_of_special_linear
        apply h_loc_6251
        rw [← HahnSeries.coeff_order_eq_zero, ← h, ← h0]
        rfl
    · left
      have eva_108 : y ≠ P.x.exists_balanced_affine_rescaling := fun h => P.off (h ▸ hy)
      have h_loc_13066 := h_loc_4094 y eva_108
      obtain ⟨p, hp⟩ := exists_valuation_center_2 _ _ (fun f hf => closure_pair_le_regular_closure _ (h_loc_24491 y) h_loc_13066 hf)
      refine ⟨p, ?_, (hgp.1 p).mpr ⟨h_loc_13066, hp⟩⟩
      intro f hf
      rw [hp]
      exact (blo_104 f).mp hf _ ⟨y, hy, (he y).1⟩


end w_arith.SmoothCurve_1
