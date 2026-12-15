import P.ArithmeticAction_M77149
import P.MapAevalEqZeroOfKerLe_M94108
import P.EventuallyAndOfFieldExtensions_M82970

namespace int_106.EffectiveFaltings_1

open CategoryTheory AlgebraicGeometry MonObj Filter Int_102 Algebra.TensorProduct
open scoped TensorProduct
variable {M : Equ_100} {A : Abe_100 M} (C : AnalyticLocalSection A.X.hom)

def SubmoduleLimitModel (P : A.TorusCoordinateRealization (algebraMap M Alg_100)) (w : C.R →ₐ[M] Alg_100) : Prop :=
  P.left = map_aeval_eq_zero_of_ker_le (w : C.R →+* Alg_100) ≫ C.ι

variable {C} {P P' : A.TorusCoordinateRealization (algebraMap M Alg_100)} {w w' : C.R →ₐ[M] Alg_100}

theorem exists_residue_field_algebra {z : C.R →+* Alg_100} (h : P.left = map_aeval_eq_zero_of_ker_le z ≫ C.ι) :
    ∃ w, SubmoduleLimitModel C P w ∧ ∀ a, w a = z a := by
  have h1 : map_aeval_eq_zero_of_ker_le (z.comp (algebraMap M C.R)) = map_aeval_eq_zero_of_ker_le (algebraMap M Alg_100) := by
    rw [chart_comp, ← C.comp, ← Category.assoc, ← h]
    exact Over.w P
  exact ⟨⟨z, RingHom.congr_fun (linearized_chart_injective h1)⟩, h, fun _ => rfl⟩

theorem SubmoduleLimitModel.plane_interpolation_bound (h : SubmoduleLimitModel C P w) (h' : SubmoduleLimitModel C P w') : w = w' :=
  AlgHom.coe_ringHom_injective (linearized_chart_injective_1 C.ι (h.symm.trans h'))

theorem SubmoduleLimitModel.eq (h : SubmoduleLimitModel C P w) (h' : SubmoduleLimitModel C P' w') (e : ∀ l, w (C.x l) = w' (C.x l)) : P = P' := by
  obtain rfl : w = w' := AlgHom.ext_of_adjoin_eq_top C.gen (by rintro _ ⟨l, rfl⟩; exact e l)
  exact Over.OverMorphism.ext (h.trans h'.symm)

theorem SubmoduleLimitModel.arithmeticAction_1 (h : SubmoduleLimitModel C P w) (ψ : bou_100 (Set.range (algebraMap M Alg_100))) :
    ∃ w', SubmoduleLimitModel C (PrimeSpectrumGeometry.arithmeticAction_1 A ψ P) w' ∧ ∀ a, w' a = ψ.1 (w a) :=
  exists_residue_field_algebra (P := PrimeSpectrumGeometry.arithmeticAction_1 A ψ P) (z := (ψ.1 : Alg_100 →+* Alg_100).comp (w : C.R →+* Alg_100)) (by
    rw [chart_comp, Category.assoc, ← show P.left = _ from h]
    rfl)

theorem exists_chart_factorization {J : Type} (C : J → AnalyticLocalSection A.X.hom) (h : ∀ y, ∃ j, y ∈ Set.range (C j).ι) :
    ∃ (j : J) (ε : (C j).R →+* M), η[A.X].left = map_aeval_eq_zero_of_ker_le ε ≫ (C j).ι := by
  obtain ⟨j, hj⟩ := h (η[A.X].left (IsLocalRing.closedPoint M))
  exact ⟨j, evaluation_chart_integrability (C j).ι _ hj⟩

theorem aeval_sub_eq_sum_mul (C C₀ : AnalyticLocalSection A.X.hom) {ε : C₀.R →+* M} (hε : η[A.X].left = map_aeval_eq_zero_of_ker_le ε ≫ C₀.ι) :
    ∃ (f : C.R ⊗[M] C.R) (g : C₀.R → C.R ⊗[M] C.R) (k : C₀.R → ℕ),
      (∀ w : C.R →ₐ[M] Alg_100, productMap w w f = 1) ∧ ∀ P P' w w', SubmoduleLimitModel C P w → SubmoduleLimitModel C P' w' →
        productMap w w' f ≠ 0 → ∃ u, SubmoduleLimitModel C₀ (P / P') u ∧
          ∀ a, u a * productMap w w' (f ^ k a) = productMap w w' (g a) := by
  let pt : ∀ {S : Type} [CommRing S] [Algebra M S], (C.R →ₐ[M] S) →
      (Over.mk (map_aeval_eq_zero_of_ker_le (algebraMap M S)) ⟶ A.X) := fun φ =>
    Over.homMk (map_aeval_eq_zero_of_ker_le φ.toRingHom ≫ C.ι) (by
      rw [Category.assoc, C.comp, ← chart_comp]
      exact congrArg map_aeval_eq_zero_of_ker_le φ.comp_algebraMap)
  let tr : ∀ {S T : Type} [CommRing S] [Algebra M S] [CommRing T] [Algebra M T], (S →ₐ[M] T) →
      (Over.mk (map_aeval_eq_zero_of_ker_le (algebraMap M T)) ⟶ Over.mk (map_aeval_eq_zero_of_ker_le (algebraMap M S))) := fun φ =>
    Over.homMk (map_aeval_eq_zero_of_ker_le φ.toRingHom) ((chart_comp _ _).symm.trans (congrArg map_aeval_eq_zero_of_ker_le φ.comp_algebraMap))
  have e1 : ∀ {T : Type} [CommRing T] [Algebra M T] (φ : C.R ⊗[M] C.R →ₐ[M] T),
      map_aeval_eq_zero_of_ker_le φ.toRingHom ≫ (pt (S := C.R ⊗[M] C.R) includeLeft / pt includeRight).left =
        (pt (φ.comp includeLeft) / pt (φ.comp includeRight)).left := fun φ => by
    have k : ∀ ρ : C.R →ₐ[M] C.R ⊗[M] C.R, tr φ ≫ pt ρ = pt (φ.comp ρ) := fun ρ =>
      Over.OverMorphism.ext ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ C.ι) (chart_comp ρ.toRingHom φ.toRingHom).symm))
    rw [← k, ← k, ← GrpObj.comp_div]
    rfl
  generalize (pt (S := C.R ⊗[M] C.R) includeLeft / pt includeRight).left = d at e1
  obtain ⟨f, h1, h2⟩ := exists_basic_open_in_neighborhood (T := C.R) («μ» := (lmul' M (S := C.R)).toRingHom)
    (fun a => ⟨a ⊗ₜ 1, by simp⟩) (C₀.ι.isOpenEmbedding.isOpen_range.preimage d.continuous)
    fun q => by
      have := e1 (lmul' M)
      rw [lmul'_comp_includeLeft, lmul'_comp_includeRight, div_self', Hom.one_def, Over.comp_left,
        hε, ← Category.assoc] at this
      exact ⟨_, (congrArg (· q) this).symm⟩
  obtain ⟨g, k, h3⟩ := localization_relation_of_weighted_sum_eq_zero C₀.ι d f h2
  refine ⟨f, g, k, fun w => ?_, fun P P' w w' hw hw' h0 => ?_⟩
  · have : productMap w w = w.comp (lmul' M) := by ext <;> simp
    rw [this]
    exact (congrArg w h1).trans (map_one w)
  · obtain ⟨z, h4, h5⟩ := h3 Alg_100 (productMap w w').toRingHom h0
    rw [e1, productMap_left, productMap_right, show pt w = P from Over.OverMorphism.ext hw.symm,
      show pt w' = P' from Over.OverMorphism.ext hw'.symm] at h4
    obtain ⟨u, abv_100, h7⟩ := exists_residue_field_algebra h4
    exact ⟨u, abv_100, fun a => by rw [h7, map_pow]; exact h5 a⟩

theorem exists_submodule_limit_model_1 {C₀ : AnalyticLocalSection A.X.hom} {ε : C₀.R →+* M} (hε : η[A.X].left = map_aeval_eq_zero_of_ker_le ε ≫ C₀.ι) :
    ∃ o, SubmoduleLimitModel C₀ 1 o ∧ ∀ a, o a = algebraMap M Alg_100 (ε a) :=
  exists_residue_field_algebra (P := 1) (C := C₀) (z := (algebraMap M Alg_100).comp ε) (by
    rw [chart_comp, Category.assoc, ← hε]
    rfl)

variable [NumberField M]

theorem exists_integrally_bounded_chart_model {J : Type} [Finite J] (C : J → AnalyticLocalSection A.X.hom)
    (h : ∀ y, ∃ j, y ∈ Set.range (C j).ι) : padic_embedding_condition_3 fun _ _ e => ∀ P : A.TorusCoordinateRealization (algebraMap M Alg_100),
      ∃ j w, SubmoduleLimitModel (C j) P w ∧ ∀ l, ‖e (w ((C j).x l))‖ ≤ 1 := by
  by_contra H
  simp only [padic_embedding_condition_3, eventually_atTop, not_exists, not_forall] at H
  choose m hm p hp hmp e P hP using H
  choose i hi using fun n => h ((P n).left (IsLocalRing.closedPoint Alg_100))
  obtain ⟨i₀, h0⟩ : ∃ i₀, ∀ᶠ n in hyperfilter ℕ, i n = i₀ := by
    simpa [Filter.Eventually] using (Ultrafilter.finite_biUnion_mem_iff (f := hyperfilter ℕ) (is := Set.univ)
      (s := fun j => {n | i n = j}) Set.finite_univ).1 (univ_mem' fun n => by simp)
  obtain ⟨n₀, hn₀⟩ := h0.exists
  have h1 : ∀ n, ∃ w : (C i₀).R →ₐ[M] Alg_100, i n = i₀ → SubmoduleLimitModel (C i₀) (P n) w := fun n => by
    by_cases k : i n = i₀
    · obtain ⟨z, hz⟩ := evaluation_chart_integrability (C i₀).ι (P n).left (k ▸ hi n)
      exact (exists_residue_field_algebra hz).imp fun w hw _ => hw.1
    · obtain ⟨z, hz⟩ := evaluation_chart_integrability (C i₀).ι (P n₀).left (hn₀ ▸ hi n₀)
      exact (exists_residue_field_algebra hz).imp fun w _ k' => (k k').elim
  choose w hw using h1
  let z : (C i₀).R →+* Germ (hyperfilter ℕ : Filter ℕ) Alg_100 :=
    (Germ.coeRingHom _).comp (RingHom.pi fun n => (w n : (C i₀).R →+* Alg_100))
  have hz : ∀ a, z a = ((fun n => w n a : ℕ → Alg_100) : Germ _ Alg_100) := fun _ => rfl
  let O : ValuationSubring (Germ (hyperfilter ℕ : Filter ℕ) Alg_100) :=
    { carrier := {y | ∃ v : ℕ → Alg_100, (v : Germ _ Alg_100) = y ∧ ∀ᶠ n in hyperfilter ℕ, ‖e n (v n)‖ ≤ 1}
      one_mem' := ⟨1, rfl, .of_forall fun n => by simp⟩
      zero_mem' := ⟨0, rfl, .of_forall fun n => by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a * b, rfl, (ha.and hb).mono fun n k => by simpa using mul_le' k.1 k.2⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a + b, rfl, (ha.and hb).mono fun n k => by simpa using lev_100 k.1 k.2⟩
      neg_mem' := by
        rintro _ ⟨a, rfl, ha⟩
        exact ⟨-a, rfl, ha.mono fun n k => by simpa using k⟩
      mem_or_inv_mem' := fun y => by
        induction y using Germ.inductionOn with | h a => ?_
        refine (Ultrafilter.em (hyperfilter ℕ) fun n => ‖e n (a n)‖ ≤ 1).imp
          (fun k => ⟨a, rfl, k⟩) fun k => ⟨a⁻¹, rfl, k.mono fun n k => ?_⟩
        simpa using inv_le_one_of_one_le₀ (not_le.1 k).le }
  have h2 : ∀ c : M, (z.comp (algebraMap M _)) c ∈ O := fun c => by
    refine ⟨_, (hz _).symm, ?_⟩
    obtain ⟨b, hb⟩ := eventually_atTop.1 (padic_embedding_norm_le_one c)
    refine ((eventually_ge_atTop b).filter_mono Nat.hyperfilter_le_atTop).mono fun n hn => ?_
    rw [AlgHom.commutes]
    exact hb _ (hn.trans (hm n)) _ (hmp n) _
  obtain ⟨Q, hQ⟩ := exists_common_number_field A.X.hom O ((z.comp (algebraMap M _)).codRestrict O h2)
    (map_aeval_eq_zero_of_ker_le z ≫ (C i₀).ι) (by rw [Category.assoc, (C i₀).comp, ← chart_comp]; rfl)
  obtain ⟨j, hj⟩ := h (Q (IsLocalRing.closedPoint O))
  obtain ⟨v, wed_100⟩ := evaluation_chart_integrability (C j).ι Q hj
  rw [wed_100, ← Category.assoc, ← chart_comp] at hQ
  obtain ⟨f, h3, h4⟩ := exists_basic_open_subset_2
    ((C j).ι.isOpenEmbedding.isOpen_range.preimage (C i₀).ι.continuous)
    (q := PrimeSpectrum.comap z (IsLocalRing.closedPoint _))
    ⟨_, (congrArg (· (IsLocalRing.closedPoint _)) hQ).symm⟩
  obtain ⟨g, k, h5⟩ := localization_relation_of_weighted_sum_eq_zero (C j).ι (C i₀).ι f h4
  have abv_100 : z f ≠ 0 := fun k => h3 (by
    change z f ∈ IsLocalRing.maximalIdeal _
    rw [k]
    exact zero_mem _)
  obtain ⟨v', h7, h_loc_9582⟩ := h5 _ z abv_100
  obtain rfl := linearized_chart_injective_1 _ (hQ.symm.trans h7)
  choose y mixed_anticommutator_eq_scaled_delta y2 using fun l => (v ((C j).x l)).2
  have h_loc_102 : ∀ l, ∀ᶠ n in hyperfilter ℕ, y l n * w n f ^ k ((C j).x l) = w n (g ((C j).x l)) :=
    fun l => Germ.coe_eq.1 ((congrArg (· * z f ^ k ((C j).x l)) (mixed_anticommutator_eq_scaled_delta l)).trans (h_loc_9582 ((C j).x l)))
  have hlo_156 : ∀ᶠ n in hyperfilter ℕ, w n f ≠ 0 :=
    Ultrafilter.eventually_not.2 fun k => abv_100 (Germ.coe_eq.2 k)
  obtain ⟨n, ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ :=
    ((h0.and hlo_156).and ((eventually_all.2 h_loc_102).and (eventually_all.2 y2))).exists
  obtain ⟨u, connected_invariant_open_comparison, card_orthogonal_set_le⟩ := h5 Alg_100 (w n : (C i₀).R →+* Alg_100) mul_106
  obtain ⟨u', differential_generating_system_seven, differential_generating_system_2⟩ := exists_residue_field_algebra ((hw n shifted_commutator_sandwich_eq_zero).trans connected_invariant_open_comparison)
  refine hP n j u' ⟨differential_generating_system_seven, fun l => ?_⟩
  rw [differential_generating_system_2, mul_right_cancel₀ (pow_ne_zero _ mul_106) ((card_orthogonal_set_le _).trans (ad_mul_vec_eq_inclusion_mul_ad_mul_projection l).symm)]
  exact scaled_product_le_scaled_sq l

end int_106.EffectiveFaltings_1
