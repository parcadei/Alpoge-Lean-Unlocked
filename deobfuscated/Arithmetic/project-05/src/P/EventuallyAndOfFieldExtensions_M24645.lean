import Mathlib.Order.Filter.FilterProduct
import P.AbelianVariety_M83666
import P.Place_M05755
import P.NonarchimedeanNormAddLe_M73002

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.AbelianVariety_1.Affine

open Filter Algebra.TensorProduct
open scoped TensorProduct

def padic_embedding_condition_2 (Φ : ∀ (p : ℕ) [Fact p.Prime], (rational_alg_closure →+* PadicAlgCl p) → Prop) : Prop :=
  ∀ᶠ m in atTop, ∀ (p : ℕ) [Fact p.Prime], m < p → ∀ e, Φ p e

variable {Φ Ψ : ∀ (p : ℕ) [Fact p.Prime], (rational_alg_closure →+* PadicAlgCl p) → Prop}

theorem padic_embedding_condition_2.mono (h : padic_embedding_condition_2 Φ) (k : ∀ p [Fact p.Prime] e, Φ p e → Ψ p e) :
    padic_embedding_condition_2 Ψ :=
  Eventually.mono h fun _ h p _ hp e => k p e (h p hp e)

theorem padic_embedding_condition_2.eve_100 (h : padic_embedding_condition_2 Φ) (k : padic_embedding_condition_2 Ψ) :
    padic_embedding_condition_2 fun p _ e => Φ p e ∧ Ψ p e :=
  (Eventually.and h k).mono fun _ h p _ hp e => ⟨h.1 p hp e, h.2 p hp e⟩

theorem padic_embedding_condition_2.pri_100 (k : ∀ p [Fact p.Prime] e, Ψ p e) : padic_embedding_condition_2 Ψ :=
  Filter.Eventually.of_forall fun _ p _ _ e => k p e

theorem padic_embedding_condition_2.padic_embedding_forall {J : Type} [Finite J] {Φ : J → ∀ (p : ℕ) [Fact p.Prime],
    (rational_alg_closure →+* PadicAlgCl p) → Prop}
    (h : ∀ j, padic_embedding_condition_2 (Φ j)) : padic_embedding_condition_2 fun p _ e => ∀ j, Φ j p e :=
  (eventually_all.2 h).mono fun _ h p _ hp e j => h j p hp e

variable {M : padic_galois_group} [NumberField M]

theorem padic_embedding_norm_bound (z : M) :
    padic_embedding_condition_2 fun _ _ e => ‖e (algebraMap M rational_alg_closure z)‖ ≤ 1 :=
  (eventually_padic_integral z).mono fun _ h p _ hp e =>
    h p hp (e.comp (algebraMap M rational_alg_closure))

variable {R : Type} [CommRing R] [Algebra M R] {n : ℕ} (x : Fin n → R)

structure PadicIntegralPair {p : ℕ} [Fact p.Prime] (e : rational_alg_closure →+* PadicAlgCl p) (r : ℝ)
    (w w' : R →ₐ[M] rational_alg_closure) :
    Prop where
  left : ∀ l, ‖e (w (x l))‖ ≤ 1
  right : ∀ l, ‖e (w' (x l))‖ ≤ 1
  sub : ∀ l, ‖e (w (x l)) - e (w' (x l))‖ ≤ r

section
variable {x} {p : ℕ} [Fact p.Prime] {e : rational_alg_closure →+* PadicAlgCl p} {r : ℝ}
    {w w' w'' : R →ₐ[M] rational_alg_closure}

omit [NumberField M] in
theorem PadicIntegralPair.symm (h : PadicIntegralPair x e r w w') : PadicIntegralPair x e r w' w :=
  ⟨h.right, h.left, fun l => (norm_sub_rev _ _).trans_le (h.sub l)⟩

omit [NumberField M] in
theorem PadicIntegralPair.trans (h : PadicIntegralPair x e r w w')
    (k : PadicIntegralPair x e r w' w'') : PadicIntegralPair x e r w w'' :=
  ⟨h.left, k.right, fun l => by simpa using Place_1.nonarchimedean_norm_add_le (h.sub l) (k.sub l)⟩

omit [NumberField M] in
theorem PadicIntegralPair.exists_root_reflection_matrix (h : PadicIntegralPair x e r w w') (hr : 0 ≤ r) :
    PadicIntegralPair x e r w w :=
  ⟨h.left, h.left, fun l => by simpa using hr⟩

theorem norm_mul_le_of_bounds {a b : PadicAlgCl p} {s t : ℝ} (h : ‖a‖ ≤ s) (k : ‖b‖ ≤ t) :
    ‖a * b‖ ≤ s * t :=
  (norm_mul _ _).trans_le (mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h))

theorem norm_mul_sub_mul_le {a a' b b' : PadicAlgCl p} (h1 : ‖a‖ ≤ 1) (h2 : ‖b'‖ ≤ 1)
    (h3 : ‖a - a'‖ ≤ r)
    (h4 : ‖b - b'‖ ≤ r) : ‖a * b - a' * b'‖ ≤ r := by
  rw [show a * b - a' * b' = a * (b - b') + (a - a') * b' by ring]
  exact Place_1.nonarchimedean_norm_add_le (by simpa using norm_mul_le_of_bounds h1 h4) (by
    simpa using norm_mul_le_of_bounds h3 h2)

end

theorem integral_pair_of_adjoin_eq_top (hx : Algebra.adjoin M (Set.range x) = ⊤) (a : R) :
    padic_embedding_condition_2 fun _ _ e =>
    ∀ r, 0 ≤ r → ∀ w w' : R →ₐ[M] rational_alg_closure, PadicIntegralPair x e r w w' →
      ‖e (w a)‖ ≤ 1 ∧ ‖e (w a) - e (w' a)‖ ≤ r := by
  have ha : a ∈ Algebra.adjoin M (Set.range x) := hx ▸ trivial
  induction ha using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨l, rfl⟩ := h
    exact .pri_100 fun _ _ _ _ _ _ _ h => ⟨h.left l, h.sub l⟩
  | algebraMap c =>
    exact (padic_embedding_norm_bound c).mono fun _ _ _ h r hr w w' _ => by simpa [hr] using h
  | add a b _ _ ha hb =>
    refine (ha.eve_100 hb).mono fun _ _ _ h r hr w w' k => ?_
    simp only [map_add]
    exact ⟨Place_1.nonarchimedean_norm_add_le (h.1 r hr w w' k).1 (h.2 r hr w w' k).1, by
      rw [add_sub_add_comm]
      exact Place_1.nonarchimedean_norm_add_le (h.1 r hr w w' k).2 (h.2 r hr w w' k).2⟩
  | mul a b _ _ ha hb =>
    refine (ha.eve_100 hb).mono fun _ _ _ h r hr w w' k => ?_
    simp only [map_mul]
    exact ⟨by simpa using norm_mul_le_of_bounds (h.1 r hr w w' k).1 (h.2 r hr w w' k).1,
      norm_mul_sub_mul_le (h.1 r hr w w' k).1 (h.2 r hr w' w k.symm).1 (h.1 r hr w w' k).2
        (h.2 r hr w w' k).2⟩

theorem padic_product_map_bound (hx : Algebra.adjoin M (Set.range x) = ⊤)
    (s : R ⊗[M] R) : padic_embedding_condition_2 fun _ _ e =>
    ∀ r, 0 ≤ r → ∀ u u' w w' : R →ₐ[M] rational_alg_closure, PadicIntegralPair x e r u u' →
      PadicIntegralPair x e r w w' →
      ‖e (productMap u w s)‖ ≤ 1 ∧ ‖e (productMap u w s) - e (productMap u' w' s)‖ ≤ r ∧
      ‖e (productMap u w s) - e (productMap u' w s) -
        (e (productMap u w' s) - e (productMap u' w' s))‖ ≤ r * r := by
  induction s using TensorProduct.induction_on with
  | zero => exact .pri_100 fun _ _ _ r hr _ _ _ _ _ _ => by simp [hr, mul_nonneg]
  | tmul a b =>
    refine ((integral_pair_of_adjoin_eq_top x hx a).eve_100
      (integral_pair_of_adjoin_eq_top x hx b)).mono fun _ _ e h r hr u u' w w' k k' => ?_
    simp only [productMap_apply_tmul, map_mul]
    refine ⟨by simpa using norm_mul_le_of_bounds (h.1 r hr _ _ k).1 (h.2 r hr _ _ k').1,
      norm_mul_sub_mul_le (h.1 r hr _ _ k).1 (h.2 r hr _ _ k'.symm).1 (h.1 r hr _ _ k).2
        (h.2 r hr _ _ k').2, ?_⟩
    convert norm_mul_le_of_bounds (h.1 r hr _ _ k).2 (h.2 r hr _ _ k').2 using 2
    ring
  | add a b ha hb =>
    refine (ha.eve_100 hb).mono fun _ _ _ h r hr u u' w w' k k' => ?_
    obtain ⟨a1, a2, a3⟩ := h.1 r hr _ _ _ _ k k'
    obtain ⟨evr_100, blm_100, def_100⟩ := h.2 r hr _ _ _ _ k k'
    simp only [map_add]
    refine ⟨Place_1.nonarchimedean_norm_add_le a1 evr_100, ?_, ?_⟩
    · convert Place_1.nonarchimedean_norm_add_le a2 blm_100 using 2
      ring
    · convert Place_1.nonarchimedean_norm_add_le a3 def_100 using 2
      ring

end ExplicitBounds_1.AbelianVariety_1.Affine

end

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.AbelianVariety_1.Affine

open CategoryTheory AlgebraicGeometry MonObj Filter Algebra.TensorProduct
open scoped TensorProduct
variable {M : padic_galois_group} {A : ProperIntegralVariety M} (C : RelativeAffineChart A.X.hom)

def is_etale_polynomial_presentation (P : A.FieldPointFunctor (algebraMap M rational_alg_closure)) (w : C.R →ₐ[M] rational_alg_closure) : Prop :=
  P.left = spec_map_1 (w : C.R →+* rational_alg_closure) ≫ C.ι

variable {C} {P P' : A.FieldPointFunctor (algebraMap M rational_alg_closure)} {w w' : C.R →ₐ[M] rational_alg_closure}

theorem exists_etale_presentation_of_spec_map {z : C.R →+* rational_alg_closure} (h : P.left = spec_map_1 z ≫ C.ι) :
    ∃ w, is_etale_polynomial_presentation C P w ∧ ∀ a, w a = z a := by
  have h1 : spec_map_1 (z.comp (algebraMap M C.R)) = spec_map_1 (algebraMap M rational_alg_closure) := by
    rw [spec_map_comp_3, ← C.comp, ← Category.assoc, ← h]
    exact Over.w P
  exact ⟨⟨z, RingHom.congr_fun (spec_map_injective_1 h1)⟩, h, fun _ => rfl⟩

theorem is_etale_polynomial_presentation.plane_interpolation_bound (h : is_etale_polynomial_presentation C P w) (h' : is_etale_polynomial_presentation C P w') : w = w' :=
  AlgHom.coe_ringHom_injective (spec_map_comp_injective C.ι (h.symm.trans h'))

theorem is_etale_polynomial_presentation.factorial_threshold_of_tag (h : is_etale_polynomial_presentation C P w) (h' : is_etale_polynomial_presentation C P' w') (e : ∀ l,
    w (C.x l) = w' (C.x l)) : P = P' := by
  obtain rfl : w = w' := AlgHom.ext_of_adjoin_eq_top C.gen (by rintro _ ⟨l, rfl⟩; exact e l)
  exact Over.OverMorphism.ext (h.trans h'.symm)

theorem is_etale_polynomial_presentation.exists_presentation_map (h : is_etale_polynomial_presentation C P w)
    (ψ : fixing_subgroup_1 (Set.range (algebraMap M rational_alg_closure))) :
    ∃ w', is_etale_polynomial_presentation C (point_endomorphism A ψ P) w' ∧ ∀ a, w' a = ψ.1 (w a) :=
  exists_etale_presentation_of_spec_map (P := point_endomorphism A ψ P) (z := (ψ.1 : rational_alg_closure →+* rational_alg_closure).comp
    (w : C.R →+* rational_alg_closure)) (by
    rw [spec_map_comp_3, Category.assoc, ← show P.left = _ from h]
    rfl)

theorem exists_affine_chart_factorization {J : Type} (C : J → RelativeAffineChart A.X.hom) (h : ∀ y, ∃ j,
    y ∈ Set.range (C j).ι) :
    ∃ (j : J) (ε : (C j).R →+* M), η[A.X].left = spec_map_1 ε ≫ (C j).ι := by
  obtain ⟨j, hj⟩ := h (η[A.X].left (IsLocalRing.closedPoint M))
  exact ⟨j, exists_affine_factorization_of_closed_point (C j).ι _ hj⟩

theorem etale_presentation_comparison (C C₀ : RelativeAffineChart A.X.hom) {ε : C₀.R →+* M}
    (hε : η[A.X].left = spec_map_1 ε ≫ C₀.ι) :
    ∃ (f : C.R ⊗[M] C.R) (g : C₀.R → C.R ⊗[M] C.R) (k : C₀.R → ℕ),
      (∀ w : C.R →ₐ[M] rational_alg_closure, productMap w w f = 1) ∧ ∀ P P' w w', is_etale_polynomial_presentation C P w →
        is_etale_polynomial_presentation C P' w' →
        productMap w w' f ≠ 0 → ∃ u, is_etale_polynomial_presentation C₀ (P / P') u ∧
          ∀ a, u a * productMap w w' (f ^ k a) = productMap w w' (g a) := by
  let pt : ∀ {S : Type} [CommRing S] [Algebra M S], (C.R →ₐ[M] S) →
      (Over.mk (spec_map_1 (algebraMap M S)) ⟶ A.X) := fun φ =>
    Over.homMk (spec_map_1 φ.toRingHom ≫ C.ι) (by
      rw [Category.assoc, C.comp, ← spec_map_comp_3]
      exact congrArg spec_map_1 φ.comp_algebraMap)
  let tr : ∀ {S T : Type} [CommRing S] [Algebra M S] [CommRing T] [Algebra M T], (S →ₐ[M] T) →
      (Over.mk (spec_map_1 (algebraMap M T)) ⟶ Over.mk (spec_map_1 (algebraMap M S))) := fun φ =>
    Over.homMk (spec_map_1 φ.toRingHom) ((spec_map_comp_3 _ _).symm.trans
      (congrArg spec_map_1 φ.comp_algebraMap))
  have e1 : ∀ {T : Type} [CommRing T] [Algebra M T] (φ : C.R ⊗[M] C.R →ₐ[M] T),
      spec_map_1 φ.toRingHom ≫ (pt (S := C.R ⊗[M] C.R) includeLeft / pt includeRight).left =
        (pt (φ.comp includeLeft) / pt (φ.comp includeRight)).left := fun φ => by
    have k : ∀ ρ : C.R →ₐ[M] C.R ⊗[M] C.R, tr φ ≫ pt ρ = pt (φ.comp ρ) := fun ρ =>
      Over.OverMorphism.ext ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ C.ι) (spec_map_comp_3 ρ.toRingHom φ.toRingHom).symm))
    rw [← k, ← k, ← GrpObj.comp_div]
    rfl
  generalize (pt (S := C.R ⊗[M] C.R) includeLeft / pt includeRight).left = d at e1
  obtain ⟨f, h1, h2⟩ := exists_basic_open_subset_of_mem (T := C.R) («μ» :=
    (lmul' M (S := C.R)).toRingHom)
    (fun a => ⟨a ⊗ₜ 1, by simp⟩) (C₀.ι.isOpenEmbedding.isOpen_range.preimage d.continuous)
    fun q => by
      have := e1 (lmul' M)
      rw [lmul'_comp_includeLeft, lmul'_comp_includeRight, div_self', Hom.one_def, Over.comp_left,
        hε, ← Category.assoc] at this
      exact ⟨_, (congrArg (· q) this).symm⟩
  obtain ⟨g, k, h3⟩ := exists_spec_lift C₀.ι d f h2
  refine ⟨f, g, k, fun w => ?_, fun P P' w w' hw hw' h0 => ?_⟩
  · have : productMap w w = w.comp (lmul' M) := by ext <;> simp
    rw [this]
    exact (congrArg w h1).trans (map_one w)
  · obtain ⟨z, h4, h5⟩ := h3 rational_alg_closure (productMap w w').toRingHom h0
    rw [e1, productMap_left, productMap_right, show pt w = P from Over.OverMorphism.ext hw.symm,
      show pt w' = P' from Over.OverMorphism.ext hw'.symm] at h4
    obtain ⟨u, abv_100, h7⟩ := exists_etale_presentation_of_spec_map h4
    exact ⟨u, abv_100, fun a => by rw [h7, map_pow]; exact h5 a⟩

theorem exists_presentation_over_algebraic_closure {C₀ : RelativeAffineChart A.X.hom} {ε : C₀.R →+* M}
    (hε : η[A.X].left = spec_map_1 ε ≫ C₀.ι) :
    ∃ o, is_etale_polynomial_presentation C₀ 1 o ∧ ∀ a, o a = algebraMap M rational_alg_closure (ε a) :=
  exists_etale_presentation_of_spec_map (P := 1) (C := C₀) (z := (algebraMap M rational_alg_closure).comp ε) (by
    rw [spec_map_comp_3, Category.assoc, ← hε]
    rfl)

variable [NumberField M]

theorem exists_padic_integral_chart {J : Type} [Finite J] (C : J → RelativeAffineChart A.X.hom)
    (h : ∀ y, ∃ j, y ∈ Set.range (C j).ι) :
      padic_embedding_condition_2 fun _ _ e => ∀ P : A.FieldPointFunctor (algebraMap M rational_alg_closure),
      ∃ j w, is_etale_polynomial_presentation (C j) P w ∧ ∀ l, ‖e (w ((C j).x l))‖ ≤ 1 := by
  by_contra H
  simp only [padic_embedding_condition_2, eventually_atTop, not_exists, not_forall] at H
  choose m hm p hp hmp e P hP using H
  choose i hi using fun n => h ((P n).left (IsLocalRing.closedPoint rational_alg_closure))
  obtain ⟨i₀, h0⟩ : ∃ i₀, ∀ᶠ n in hyperfilter ℕ, i n = i₀ := by
    simpa [Filter.Eventually] using (Ultrafilter.finite_biUnion_mem_iff (f := hyperfilter ℕ)
      (is := Set.univ)
      (s := fun j => {n | i n = j}) Set.finite_univ).1 (univ_mem' fun n => by simp)
  obtain ⟨n₀, hn₀⟩ := h0.exists
  have h1 : ∀ n, ∃ w : (C i₀).R →ₐ[M] rational_alg_closure, i n = i₀ → is_etale_polynomial_presentation (C i₀) (P n) w :=
    fun n => by
    by_cases k : i n = i₀
    · obtain ⟨z, hz⟩ := exists_affine_factorization_of_closed_point (C i₀).ι (P n).left (k ▸ hi n)
      exact (exists_etale_presentation_of_spec_map hz).imp fun w hw _ => hw.1
    · obtain ⟨z, hz⟩ := exists_affine_factorization_of_closed_point (C i₀).ι (P n₀).left (hn₀ ▸ hi n₀)
      exact (exists_etale_presentation_of_spec_map hz).imp fun w _ k' => (k k').elim
  choose w hw using h1
  let z : (C i₀).R →+* Germ (hyperfilter ℕ : Filter ℕ) rational_alg_closure :=
    (Germ.coeRingHom _).comp (RingHom.pi fun n => (w n : (C i₀).R →+* rational_alg_closure))
  have hz : ∀ a, z a = ((fun n => w n a : ℕ → rational_alg_closure) : Germ _ rational_alg_closure) := fun _ => rfl
  let O : ValuationSubring (Germ (hyperfilter ℕ : Filter ℕ) rational_alg_closure) :=
    { carrier := {y | ∃ v : ℕ → rational_alg_closure, (v : Germ _ rational_alg_closure) = y ∧ ∀ᶠ n in hyperfilter ℕ,
      ‖e n (v n)‖ ≤ 1}
      one_mem' := ⟨1, rfl, .of_forall fun n => by simp⟩
      zero_mem' := ⟨0, rfl, .of_forall fun n => by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a * b, rfl, (ha.and hb).mono fun n k => by simpa using norm_mul_le_of_bounds k.1 k.2⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a + b, rfl, (ha.and hb).mono fun n k => by
          simpa using Place_1.nonarchimedean_norm_add_le k.1 k.2⟩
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
    obtain ⟨b, hb⟩ := eventually_atTop.1 (padic_embedding_norm_bound c)
    refine ((eventually_ge_atTop b).filter_mono Nat.hyperfilter_le_atTop).mono fun n hn => ?_
    rw [AlgHom.commutes]
    exact hb _ (hn.trans (hm n)) _ (hmp n) _
  obtain ⟨Q, hQ⟩ :=
    exists_valuation_ring_extension A.X.hom O ((z.comp (algebraMap M _)).codRestrict O h2)
    (spec_map_1 z ≫ (C i₀).ι) (by rw [Category.assoc, (C i₀).comp, ← spec_map_comp_3]; rfl)
  obtain ⟨j, hj⟩ := h (Q (IsLocalRing.closedPoint O))
  obtain ⟨v, wed_100⟩ := exists_affine_factorization_of_closed_point (C j).ι Q hj
  rw [wed_100, ← Category.assoc, ← spec_map_comp_3] at hQ
  obtain ⟨f, h3, h4⟩ := exists_basic_open_subset
    ((C j).ι.isOpenEmbedding.isOpen_range.preimage (C i₀).ι.continuous)
    (q := PrimeSpectrum.comap z (IsLocalRing.closedPoint _))
    ⟨_, (congrArg (· (IsLocalRing.closedPoint _)) hQ).symm⟩
  obtain ⟨g, k, h5⟩ := exists_spec_lift (C j).ι (C i₀).ι f h4
  have abv_100 : z f ≠ 0 := fun k => h3 (by
    change z f ∈ IsLocalRing.maximalIdeal _
    rw [k]
    exact zero_mem _)
  obtain ⟨v', h7, h_loc_9582⟩ := h5 _ z abv_100
  obtain rfl := spec_map_comp_injective _ (hQ.symm.trans h7)
  choose y mixed_anticommutator_eq_scaled_delta y2 using fun l => (v ((C j).x l)).2
  have h_loc_102 : ∀ l, ∀ᶠ n in hyperfilter ℕ, y l n * w n f ^ k ((C j).x l) = w n (g ((C j).x l)) :=
    fun l => Germ.coe_eq.1 ((congrArg (· * z f ^ k ((C j).x l)) (mixed_anticommutator_eq_scaled_delta l)).trans (h_loc_9582 ((C j).x l)))
  have hlo_156 : ∀ᶠ n in hyperfilter ℕ, w n f ≠ 0 :=
    Ultrafilter.eventually_not.2 fun k => abv_100 (Germ.coe_eq.2 k)
  obtain ⟨n, ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ :=
    ((h0.and hlo_156).and ((eventually_all.2 h_loc_102).and (eventually_all.2 y2))).exists
  obtain ⟨u, connected_invariant_open_comparison, card_orthogonal_set_le⟩ := h5 rational_alg_closure (w n : (C i₀).R →+* rational_alg_closure) mul_106
  obtain ⟨u', differential_generating_system_seven, differential_generating_system_2⟩ := exists_etale_presentation_of_spec_map ((hw n shifted_commutator_sandwich_eq_zero).trans connected_invariant_open_comparison)
  refine hP n j u' ⟨differential_generating_system_seven, fun l => ?_⟩
  rw [differential_generating_system_2, mul_right_cancel₀ (pow_ne_zero _ mul_106) ((card_orthogonal_set_le _).trans (ad_mul_vec_eq_inclusion_mul_ad_mul_projection l).symm)]
  exact scaled_product_le_scaled_sq l

end ExplicitBounds_1.AbelianVariety_1.Affine

end

section
open ExplicitBounds_1.torsion_conjecture
namespace ExplicitBounds_1.AbelianVariety_1.Affine

open CategoryTheory AlgebraicGeometry MonObj Filter Algebra.TensorProduct
open scoped TensorProduct
variable {M : padic_galois_group} [NumberField M] {A : ProperIntegralVariety M} (C : RelativeAffineChart A.X.hom)
    {C₀ : RelativeAffineChart A.X.hom} {ε : C₀.R →+* M}
  (hε : η[A.X].left = spec_map_1 ε ≫ C₀.ι) {o : C₀.R →ₐ[M] rational_alg_closure} (h1 : is_etale_polynomial_presentation C₀ 1 o)
  (h2 : ∀ a, o a = algebraMap M rational_alg_closure (ε a))
include hε h2

theorem exists_etale_comparison_tensors :
    ∃ F H : Fin C₀.n → C.R ⊗[M] C.R, padic_embedding_condition_2 fun _ _ e => ∀ r, 0 ≤ r → r < 1 →
    ∀ P P' w w', is_etale_polynomial_presentation C P w → is_etale_polynomial_presentation C P' w' → PadicIntegralPair C.x e r w w' → ∃ u,
      is_etale_polynomial_presentation C₀ (P / P') u ∧ ∀ l,
      ‖e (productMap w w' (F l)) - 1‖ ≤ r ∧ (e (u (C₀.x l)) - e (o (C₀.x l))) *
        e (productMap w w' (F l)) = e (productMap w w' (H l)) := by
  obtain ⟨f, g, k, h3, h4⟩ := etale_presentation_comparison C C₀ hε
  refine ⟨fun l => f ^ k (C₀.x l),
    fun l => g (C₀.x l) - algebraMap M _ (ε (C₀.x l)) * f ^ k (C₀.x l),
    ((padic_product_map_bound C.x C.gen f).eve_100
      (padic_embedding_condition_2.padic_embedding_forall fun l =>
      padic_product_map_bound C.x C.gen (f ^ k (C₀.x l)))).mono
      fun p _ e h r tendsto_inv_pow_at_top_zero r1 P P' w w' shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection => ?_⟩
  have h5 := (h.1 r tendsto_inv_pow_at_top_zero _ _ _ _ (ad_mul_vec_eq_inclusion_mul_ad_mul_projection.exists_root_reflection_matrix tendsto_inv_pow_at_top_zero) ad_mul_vec_eq_inclusion_mul_ad_mul_projection.symm).2.1
  obtain ⟨u, abv_100, h7⟩ := h4 P P' w w' shifted_commutator_sandwich_eq_zero mul_106 fun h0 => by
    rw [h0, h3, map_zero, map_one, zero_sub, norm_neg, norm_one] at h5
    exact h5.not_gt r1
  refine ⟨u, abv_100, fun l => ⟨?_, ?_⟩⟩
  · have := (h.2 l r tendsto_inv_pow_at_top_zero _ _ _ _ (ad_mul_vec_eq_inclusion_mul_ad_mul_projection.exists_root_reflection_matrix tendsto_inv_pow_at_top_zero) ad_mul_vec_eq_inclusion_mul_ad_mul_projection.symm).2.1
    rwa [map_pow (productMap w w), h3, one_pow, map_one] at this
  · rw [map_sub, map_mul, AlgHom.commutes, ← h2, ← h7, ← map_sub, ← map_mul, sub_mul]

include h1

theorem exists_nearby_etale_presentation : padic_embedding_condition_2 fun _ _ e => ∀ r, 0 ≤ r → r < 1 →
    ∀ P P' w w', is_etale_polynomial_presentation C P w → is_etale_polynomial_presentation C P' w' →
    PadicIntegralPair C.x e r w w' → ∃ u, is_etale_polynomial_presentation C₀ (P / P') u ∧
      PadicIntegralPair C₀.x e r u o := by
  obtain ⟨F, H, h3⟩ := exists_etale_comparison_tensors C hε h2
  refine (h3.eve_100 ((padic_embedding_condition_2.padic_embedding_forall fun l =>
    padic_product_map_bound C.x C.gen (H l)).eve_100
    (padic_embedding_condition_2.padic_embedding_forall fun l =>
      padic_embedding_norm_bound (ε (C₀.x l))))).mono fun p _ e h r tendsto_inv_pow_at_top_zero r1 P P' w w' shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection =>
        ?_
  obtain ⟨u, h4, h5⟩ := h.1 r tendsto_inv_pow_at_top_zero r1 P P' w w' shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  obtain ⟨u', abv_100, h7⟩ := h.1 r tendsto_inv_pow_at_top_zero r1 P P w w shifted_commutator_sandwich_eq_zero shifted_commutator_sandwich_eq_zero (ad_mul_vec_eq_inclusion_mul_ad_mul_projection.exists_root_reflection_matrix tendsto_inv_pow_at_top_zero)
  obtain rfl := h1.plane_interpolation_bound (div_self' P ▸ abv_100)
  have h_loc_9582 : ∀ l, ‖e (u (C₀.x l)) - e (o (C₀.x l))‖ ≤ r := fun l => by
    have scaled_product_le_scaled_sq := (h.2.1 l r tendsto_inv_pow_at_top_zero _ _ _ _ (ad_mul_vec_eq_inclusion_mul_ad_mul_projection.exists_root_reflection_matrix tendsto_inv_pow_at_top_zero) ad_mul_vec_eq_inclusion_mul_ad_mul_projection.symm).2.1
    have connected_invariant_open_comparison : ‖e (productMap w w' (F l))‖ = 1 := by
      rw [Place_1.norm_eq_of_sub_lt_2 (a := (1 : PadicAlgCl p))
        (by rw [norm_sub_rev, norm_one]; exact (h5 l).1.trans_lt r1), norm_one]
    rwa [← (h7 l).2, sub_self, zero_mul, sub_zero, ← (h5 l).2, norm_mul, connected_invariant_open_comparison,
      _root_.mul_one] at scaled_product_le_scaled_sq
  have h_loc_102 : ∀ l, ‖e (o (C₀.x l))‖ ≤ 1 := fun l => (h2 _).symm ▸ h.2.2 l
  exact ⟨u, h4, fun l => by
    simpa using Place_1.nonarchimedean_norm_add_le ((h_loc_9582 l).trans r1.le) (h_loc_102 l), h_loc_102, h_loc_9582⟩

omit C in
theorem padic_coordinate_difference_bound_1 : padic_embedding_condition_2 fun _ _ e => ∀ r, 0 ≤ r → r < 1 →
    ∀ P P' w w' u, is_etale_polynomial_presentation C₀ P w →
    is_etale_polynomial_presentation C₀ P' w' → is_etale_polynomial_presentation C₀ (P / P') u → PadicIntegralPair C₀.x e r w o →
      PadicIntegralPair C₀.x e r w' o →
    PadicIntegralPair C₀.x e r u o → ∀ l, ‖e (u (C₀.x l)) - e (o (C₀.x l)) -
      (e (w (C₀.x l)) - e (w' (C₀.x l)))‖ ≤ r * r := by
  obtain ⟨F, H, h3⟩ := exists_etale_comparison_tensors C₀ hε h2
  refine (h3.eve_100 (padic_embedding_condition_2.padic_embedding_forall fun l =>
    padic_product_map_bound C₀.x C₀.gen (H l))).mono
    fun p _ e h r tendsto_inv_pow_at_top_zero r1 P P' w w' u shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq connected_invariant_open_comparison card_orthogonal_set_le l => ?_
  obtain ⟨_, a1, a2⟩ := h.1 r tendsto_inv_pow_at_top_zero r1 P P' w w' shifted_commutator_sandwich_eq_zero mul_106 (scaled_product_le_scaled_sq.trans connected_invariant_open_comparison.symm)
  obtain ⟨_, evr_100, blm_100⟩ := h.1 r tendsto_inv_pow_at_top_zero r1 P 1 w o shifted_commutator_sandwich_eq_zero h1 scaled_product_le_scaled_sq
  obtain ⟨_, c1, c2⟩ := h.1 r tendsto_inv_pow_at_top_zero r1 P' 1 w' o mul_106 h1 connected_invariant_open_comparison
  obtain ⟨_, d1, d2⟩ := h.1 r tendsto_inv_pow_at_top_zero r1 P' P' w' w' mul_106 mul_106 (connected_invariant_open_comparison.exists_root_reflection_matrix tendsto_inv_pow_at_top_zero)
  obtain rfl := ad_mul_vec_eq_inclusion_mul_ad_mul_projection.plane_interpolation_bound a1
  obtain rfl := shifted_commutator_sandwich_eq_zero.plane_interpolation_bound (div_one P ▸ evr_100)
  obtain rfl := mul_106.plane_interpolation_bound (div_one P' ▸ c1)
  obtain rfl := h1.plane_interpolation_bound (div_self' P' ▸ d1)
  have s1 := (h.2 l r tendsto_inv_pow_at_top_zero _ _ _ _ scaled_product_le_scaled_sq connected_invariant_open_comparison).2.2
  have s2 := (h.2 l r tendsto_inv_pow_at_top_zero _ _ _ _ connected_invariant_open_comparison connected_invariant_open_comparison).2.2
  convert Place_1.norm_sub_le_of_norm_le (Place_1.nonarchimedean_norm_add_le (Place_1.norm_sub_le_of_norm_le
    (Place_1.norm_sub_le_of_norm_le s1 s2) (norm_mul_le_of_bounds (card_orthogonal_set_le.sub l) (a2 l).1))
    (norm_mul_le_of_bounds (scaled_product_le_scaled_sq.sub l) (blm_100 l).1)) (norm_mul_le_of_bounds (connected_invariant_open_comparison.sub l) (c2 l).1) using 2
  linear_combination (a2 l).2 - (blm_100 l).2 + (c2 l).2 - (d2 l).2

omit C in
theorem eq_one_of_coprime_torsion :
    padic_embedding_condition_2 fun p _ e => ∀ Q u, is_etale_polynomial_presentation C₀ Q u → ∀ r < 1,
    PadicIntegralPair C₀.x e r u o →
    ∀ N : ℕ, N.Coprime p → Q ^ N = 1 → Q = 1 := by
  refine ((exists_nearby_etale_presentation C₀ hε h1 h2).eve_100
    (padic_coordinate_difference_bound_1 hε h1 h2)).mono
    fun p hp e h Q u shifted_commutator_sandwich_eq_zero r₀ r1 mul_106 N hN hQ => ?_
  obtain ⟨r, hr⟩ : ∃ r, r = ‖fun l => e (u (C₀.x l)) - e (o (C₀.x l))‖ := ⟨_, rfl⟩
  have tendsto_inv_pow_at_top_zero : 0 ≤ r := hr ▸ norm_nonneg _
  have r2 : r < 1 := hr ▸ (pi_norm_lt_iff one_pos).2 fun l => (mul_106.sub l).trans_lt r1
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : PadicIntegralPair C₀.x e r u o := ⟨mul_106.left, mul_106.right, fun l => hr ▸ norm_le_pi_norm
    (fun l => e (u (C₀.x l)) - e (o (C₀.x l))) l⟩
  have key : ∀ n : ℕ, ∃ v, is_etale_polynomial_presentation C₀ (Q⁻¹ ^ n) v ∧ PadicIntegralPair C₀.x e r v o ∧ ∀ l,
      ‖e (v (C₀.x l)) - e (o (C₀.x l)) + n * (e (u (C₀.x l)) - e (o (C₀.x l)))‖ ≤ r * r := by
    intro n
    induction n with
    | zero => exact ⟨o, h1, ad_mul_vec_eq_inclusion_mul_ad_mul_projection.symm.exists_root_reflection_matrix tendsto_inv_pow_at_top_zero, fun l => by simpa using mul_nonneg tendsto_inv_pow_at_top_zero tendsto_inv_pow_at_top_zero⟩
    | succ n ih =>
      obtain ⟨v, a1, a2, a3⟩ := ih
      obtain ⟨v', evr_100, blm_100⟩ := h.1 r tendsto_inv_pow_at_top_zero r2 _ _ _ _ a1 shifted_commutator_sandwich_eq_zero (a2.trans ad_mul_vec_eq_inclusion_mul_ad_mul_projection.symm)
      refine ⟨v', by rwa [pow_succ, ← div_eq_mul_inv], blm_100, fun l => ?_⟩
      convert Place_1.nonarchimedean_norm_add_le (h.2 r tendsto_inv_pow_at_top_zero r2 _ _ _ _ _ a1 shifted_commutator_sandwich_eq_zero evr_100 a2 ad_mul_vec_eq_inclusion_mul_ad_mul_projection blm_100 l) (a3 l) using 2
      push_cast
      ring
  obtain ⟨v, a1, -, a3⟩ := key N
  rw [inv_pow, hQ, inv_one] at a1
  obtain rfl := h1.plane_interpolation_bound a1
  have hN' : ‖(N : PadicAlgCl p)‖ = 1 := (IsUltrametricDist.norm_natCast_le_one _ _).antisymm
    (not_lt.1 fun k =>
      hp.out.coprime_iff_not_dvd.1 hN.symm (ProjectiveCoordinateCover.padic_norm_nat_cast_lt_one.1 k))
  have h3 : r ≤ r * r := hr.trans_le ((pi_norm_le_iff_of_nonneg (mul_nonneg tendsto_inv_pow_at_top_zero tendsto_inv_pow_at_top_zero)).2 fun l => by
    simpa [hN'] using a3 l)
  have h4 : r = 0 := by nlinarith
  exact shifted_commutator_sandwich_eq_zero.factorial_threshold_of_tag h1 fun l => e.injective (sub_eq_zero.1 (norm_le_zero_iff.1 (h4 ▸ ad_mul_vec_eq_inclusion_mul_ad_mul_projection.sub l)))

omit C hε h1 h2 in
theorem arithmetic_variety_condition_holds : eventual_padic_abelian_variety_condition := by
  intro M _ A
  obtain ⟨J, _, C, hC⟩ := exists_relative_affine_cover A.X.hom
  obtain ⟨j₀, ε, hε⟩ := exists_affine_chart_factorization C hC
  obtain ⟨o, h1, h2⟩ := exists_presentation_over_algebraic_closure hε
  obtain ⟨m, hm⟩ :=
    ((exists_padic_integral_chart C hC).eve_100 ((padic_embedding_condition_2.padic_embedding_forall fun j =>
    exists_nearby_etale_presentation (C j) hε h1 h2).eve_100
    (eq_one_of_coprime_torsion hε h1 h2))).exists
  refine ⟨m, fun p _ e hp N hN ψ hψ hI P hP => ?_⟩
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := hm p hp e
  obtain ⟨j, w, a1, a2⟩ := shifted_commutator_sandwich_eq_zero P
  obtain ⟨w', evr_100, blm_100⟩ := a1.exists_presentation_map ⟨ψ, hψ⟩
  have c1 : ∀ l, ‖e (w' ((C j).x l)) - e (w ((C j).x l))‖ < 1 := fun l => by
    simpa [blm_100] using hI _ (a2 l)
  have c2 := (pi_norm_lt_iff one_pos).2 c1
  obtain ⟨u, d1, d2⟩ := mul_106 j _ (norm_nonneg _) c2 _ _ _ _ evr_100 a1
    ⟨fun l => by simpa using Place_1.nonarchimedean_norm_add_le (c1 l).le (a2 l), a2, norm_le_pi_norm
      fun l => e (w' ((C j).x l)) - e (w ((C j).x l))⟩
  exact (prescribed_local_factors_iff_image_eq ⟨ψ, hψ⟩).2 (div_eq_one.1 (ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ u d1 _ c2 d2 N hN
    (by rw [div_pow, ← map_pow, hP, map_one, div_one])))

end ExplicitBounds_1.AbelianVariety_1.Affine

end
