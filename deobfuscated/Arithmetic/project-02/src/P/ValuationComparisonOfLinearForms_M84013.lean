import P.ModelLiftingPrinciples_M96740
import P.WeierstrassLevelStructure_M41188

noncomputable section

open Set Filter Topology Polynomial Equiv Complex Real

namespace w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace

open ContinuousPolynomial_2

variable {k d : ℕ}

section Frame

variable (hI : analytic_derivative_condition_9) (hP : IndexedResidueComparison) (hk : 0 < k)

private def separability_radius : GaloisEquivariantPlaneData k d → ℝ := (hI k d hk).choose

private def plane_parameter_value : GaloisEquivariantPlaneData k d × ℂ → ℂ := (hI k d hk).choose_spec.choose

private theorem continuous_polynomial_transform : Continuous (separability_radius hI hk (d := d)) ∧
    ContinuousOn (plane_parameter_value hI hk) {w : GaloisEquivariantPlaneData k d × ℂ | separability_radius hI hk w.1 < ‖w.2‖} ∧
    ∀ (u : GaloisEquivariantPlaneData k d) t, separability_radius hI hk u < ‖t‖ → t ≠ 0 ∧ (u.F (t ^ k)).Separable ∧
      BijOn (fun t' => plane_parameter_value hI hk (u, t')) {t' | t' ^ k = t ^ k} ((u.F (t ^ k)).rootSet ℂ) :=
  (hI k d hk).choose_spec.choose_spec

private def plane_height (u : GaloisEquivariantPlaneData k d) : ℝ := (|separability_radius hI hk u| + 1) ^ k

private theorem one_le_plane_data_bound (u : GaloisEquivariantPlaneData k d) : 1 ≤ plane_height hI hk u :=
  one_le_pow₀ (by linarith [abs_nonneg (separability_radius hI hk u)])

private theorem continuous_plane_parameter_map : Continuous (plane_height hI hk (d := d)) :=
  (((continuous_polynomial_transform hI hk).1.abs).add continuous_const).pow k

private theorem separable_and_root {u : GaloisEquivariantPlaneData k d} {t T : ℂ} (ht : t ^ k = T)
    (hT : plane_height hI hk u ≤ ‖T‖) : (u.F T).Separable ∧ (u.F T).IsRoot (plane_parameter_value hI hk (u, t)) := by
  obtain ⟨-, hsep, hbij⟩ := (continuous_polynomial_transform hI hk).2.2 u t (lt_norm_of_pow_eq hk ht hT)
  subst ht
  refine ⟨hsep, ?_⟩
  have hmem := hbij.mapsTo (show t ∈ {t' | t' ^ k = t ^ k} from rfl)
  rw [mem_rootSet] at hmem
  simpa [aeval_def] using hmem.2

private theorem plane_parameter_injective {u : GaloisEquivariantPlaneData k d} {t t' T : ℂ} (ht : t ^ k = T) (ht' : t' ^ k = T)
    (hT : plane_height hI hk u ≤ ‖T‖) (h : plane_parameter_value hI hk (u, t) = plane_parameter_value hI hk (u, t')) : t = t' := by
  obtain ⟨-, -, hbij⟩ := (continuous_polynomial_transform hI hk).2.2 u t (lt_norm_of_pow_eq hk ht hT)
  exact hbij.injOn (show t ∈ {t'' | t'' ^ k = t ^ k} from rfl)
    (show t' ∈ {t'' | t'' ^ k = t ^ k} by simp [ht, ht']) h

private theorem separable_of_radius_le {u : GaloisEquivariantPlaneData k d} {T : ℂ} (hT : plane_height hI hk u ≤ ‖T‖) :
    (u.F T).Separable := by
  have adj_101 : T ≠ 0 := by
    rintro rfl; have := one_le_plane_data_bound hI hk u; simp at hT; linarith
  exact (separable_and_root hI hk (t := complex_integer_term k 0 (log T)) (by rw [complex_integer_term_pow hk, exp_log adj_101]) hT).1

private theorem continuous_root_family {X : Type*} [TopologicalSpace X] {s : Set X}
    {u : X → GaloisEquivariantPlaneData k d} {t T : X → ℂ} (hu : ContinuousOn u s) (ht : ContinuousOn t s)
    (ten_101 : ∀ x ∈ s, t x ^ k = T x) (hT : ∀ x ∈ s, plane_height hI hk (u x) ≤ ‖T x‖) :
    ContinuousOn (fun x => plane_parameter_value hI hk (u x, t x)) s :=
  (continuous_polynomial_transform hI hk).2.1.comp (hu.prodMk ht) fun x hx => lt_norm_of_pow_eq hk (ten_101 x hx) (hT x hx)

private def plane_parameter_region (k d : ℕ) : Set (GaloisEquivariantPlaneData k d × ℝ × ℝ) := {q | ∀ t, EquivariantDomainMap q.1 q.2.1 t}

include hP hk in
private theorem eventually_equivariant_domain_map_2 {u : GaloisEquivariantPlaneData k d} {a : ℝ} (h : ∀ t, EquivariantDomainMap u a t) :
    ∀ᶠ w in 𝓝 (u, a), ∀ t, EquivariantDomainMap w.1 w.2 t := by
  obtain ⟨ρ, hρ⟩ := ((hP k d hk).2.2 u).2.2.1
  have hopen : IsOpen {w : GaloisEquivariantPlaneData k d × ℂ | (w.1.F w.2).Separable} := (hP k d hk).2.1
  let m : (GaloisEquivariantPlaneData k d × ℝ) × ℝ → GaloisEquivariantPlaneData k d × ℂ := fun z => (z.1.1, (⟨z.1.2, z.2⟩ : ℂ))
  have uniform_intermediate_valuation_condition_1 : Continuous m := by
    refine continuous_fst.fst.prodMk ?_
    exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_fst.snd.prodMk continuous_snd)
  have h1 : ∀ᶠ w in 𝓝 (u, a), ∀ t ∈ Icc (-(|ρ| + 1)) (|ρ| + 1), EquivariantDomainMap w.1 w.2 t := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hm : m ⁻¹' {w : GaloisEquivariantPlaneData k d × ℂ | (w.1.F w.2).Separable} ∈ 𝓝 ((u, a), t) :=
      uniform_intermediate_valuation_condition_1.continuousAt.preimage_mem_nhds (hopen.mem_nhds (h t))
    filter_upwards [hm] with z hz
    exact hz
  have h2 : ∀ᶠ w in 𝓝 (u, a), ∀ T : ℂ, ρ < ‖T‖ → (w.1.F T).Separable :=
    (continuous_fst.continuousAt (x := (u, a))).eventually hρ
  filter_upwards [h1, h2] with w hw1 exists_norm_reduction t
  by_cases ht : t ∈ Icc (-(|ρ| + 1)) (|ρ| + 1)
  · exact hw1 t ht
  · have ht' : |ρ| + 1 < |t| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with ht | ht
      · exact lt_abs.mpr (Or.inr (by linarith))
      · exact lt_abs.mpr (Or.inl ht)
    have has_fderiv_at_im_of_has_deriv_at := Complex.abs_im_le_norm (⟨w.2, t⟩ : ℂ)
    exact exists_norm_reduction _ (by simp only at has_fderiv_at_im_of_has_deriv_at; linarith [le_abs_self ρ])

include hP hk in
private theorem is_open_plane_parameter_region : IsOpen (plane_parameter_region k d) := by
  refine isOpen_iff_mem_nhds.2 fun q hq => ?_
  exact (continuous_fst.prodMk continuous_snd.fst).continuousAt.eventually
    (eventually_equivariant_domain_map_2 hP hk (u := q.1) (a := q.2.1) hq)

private def depth (u : GaloisEquivariantPlaneData k d) (h : ℝ) : ℝ := min h (-plane_height hI hk u)

private def exists_uniform_bound_of_induction (z : unitInterval × plane_parameter_region k d) : GaloisEquivariantPlaneData k d × ℂ :=
  (z.2.1.1, ⟨z.2.1.2.1, depth hI hk z.2.1.1 z.2.1.2.2 +
    (z.1 : ℝ) * (z.2.1.2.2 - depth hI hk z.2.1.1 z.2.1.2.2)⟩)

private theorem continuous_uniform_bound : Continuous (exists_uniform_bound_of_induction hI hk (d := d)) := by
  have hf := continuous_plane_parameter_map hI hk (d := d)
  have wed_100 : Continuous fun z : unitInterval × plane_parameter_region k d => z.2.1 :=
    continuous_subtype_val.comp continuous_snd
  have h1 : Continuous fun z : unitInterval × plane_parameter_region k d => z.2.1.2.2 := wed_100.snd.snd
  have h2 : Continuous fun z : unitInterval × plane_parameter_region k d => -plane_height hI hk z.2.1.1 :=
    (hf.comp wed_100.fst).neg
  unfold exists_uniform_bound_of_induction depth
  exact wed_100.fst.prodMk (continuous_complex_mk wed_100.snd.fst
    ((h1.min h2).add ((continuous_subtype_val.comp continuous_fst).mul (h1.sub (h1.min h2)))))

private theorem inductive_polynomial_separable (z : unitInterval × plane_parameter_region k d) :
    ((exists_uniform_bound_of_induction hI hk z).1.F (exists_uniform_bound_of_induction hI hk z).2).Separable :=
  z.2.2 _

private def plane_parameter_coordinate (j : Fin k) (q : plane_parameter_region k d) : ℂ :=
  plane_parameter_value hI hk (q.1.1, complex_integer_term k j (log ⟨q.1.2.1, depth hI hk q.1.1 q.1.2.2⟩))

private theorem depth_le_explicit_bound (u : GaloisEquivariantPlaneData k d) (h : ℝ) : depth hI hk u h ≤ -plane_height hI hk u :=
  min_le_right _ _
private theorem depth_mem_slit_plane (u : GaloisEquivariantPlaneData k d) (a h : ℝ) :
    (⟨a, depth hI hk u h⟩ : ℂ) ∈ slitPlane ∧ plane_height hI hk u ≤ ‖(⟨a, depth hI hk u h⟩ : ℂ)‖ := by
  have h1 := depth_le_explicit_bound hI hk u h
  have h2 := one_le_plane_data_bound hI hk u
  refine ⟨Or.inr (by simp only; linarith), ?_⟩
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  simp only
  rw [abs_of_neg (by linarith)]
  linarith
private theorem continuous_plane_root_parameter (j : Fin k) : Continuous (plane_parameter_coordinate hI hk (d := d) j) := by
  have wed_100 : Continuous fun q : plane_parameter_region k d => q.1 := continuous_subtype_val
  have hT : Continuous fun q : plane_parameter_region k d => (⟨q.1.2.1, depth hI hk q.1.1 q.1.2.2⟩ : ℂ) :=
    continuous_complex_mk wed_100.snd.fst (wed_100.snd.snd.min ((continuous_plane_parameter_map hI hk).comp wed_100.fst).neg)
  have hL : Continuous fun q : plane_parameter_region k d => log ⟨q.1.2.1, depth hI hk q.1.1 q.1.2.2⟩ :=
    continuous_iff_continuousAt.2 fun q =>
      hT.continuousAt.clog (depth_mem_slit_plane hI hk q.1.1 q.1.2.1 q.1.2.2).1
  rw [← continuousOn_univ]
  refine continuous_root_family hI hk (T := fun q : plane_parameter_region k d => (⟨q.1.2.1, depth hI hk q.1.1 q.1.2.2⟩ : ℂ))
    wed_100.fst.continuousOn ((continuous_complex_integer_term _).comp hL).continuousOn
    (fun q _ => ?_) (fun q _ => (depth_mem_slit_plane hI hk q.1.1 q.1.2.1 q.1.2.2).2)
  rw [complex_integer_term_pow hk, exp_log (slitPlane_ne_zero (depth_mem_slit_plane hI hk q.1.1 q.1.2.1 q.1.2.2).1)]

private theorem is_root_parameter_branch (j : Fin k) (q : plane_parameter_region k d) :
    ((exists_uniform_bound_of_induction hI hk (0, q)).1.F (exists_uniform_bound_of_induction hI hk (0, q)).2).IsRoot (plane_parameter_coordinate hI hk j q) := by
  have hT : (exists_uniform_bound_of_induction hI hk (0, q)).2 = ⟨q.1.2.1, depth hI hk q.1.1 q.1.2.2⟩ :=
    Complex.ext rfl (by simp [exists_uniform_bound_of_induction])
  have sp := depth_mem_slit_plane hI hk q.1.1 q.1.2.1 q.1.2.2
  rw [hT]
  exact (separable_and_root hI hk ((complex_integer_term_pow hk _ _).trans (exp_log (slitPlane_ne_zero sp.1))) sp.2).2

include hP in
private theorem exists_root_family_with_initial_values (j : Fin k) :
    ∃ G : unitInterval × plane_parameter_region k d → ℂ, Continuous G ∧
      (∀ z, ((exists_uniform_bound_of_induction hI hk z).1.F (exists_uniform_bound_of_induction hI hk z).2).IsRoot (G z)) ∧
      ∀ q, G (0, q) = plane_parameter_coordinate hI hk j q :=
  separable_root_homotopy_lift hP hk _ _ (continuous_uniform_bound hI hk) (continuous_plane_root_parameter hI hk j)
    (inductive_polynomial_separable hI hk) (is_root_parameter_branch hI hk j)

include hP in
private def plane_coordinate_path (j : Fin k) : unitInterval × plane_parameter_region k d → ℂ :=
  (exists_root_family_with_initial_values hI hP hk j).choose

open scoped Classical in
private def plane_coordinate (j : Fin k) (q : GaloisEquivariantPlaneData k d × ℝ × ℝ) : ℂ :=
  if hq : q ∈ plane_parameter_region k d then plane_coordinate_path hI hP hk j (1, ⟨q, hq⟩) else 0

private theorem parameter_transport_one (q : GaloisEquivariantPlaneData k d × ℝ × ℝ) (hq : q ∈ plane_parameter_region k d) :
    exists_uniform_bound_of_induction hI hk (1, ⟨q, hq⟩) = (q.1, ⟨q.2.1, q.2.2⟩) :=
  Prod.ext rfl (Complex.ext rfl (by simp [exists_uniform_bound_of_induction]))
private theorem is_root_plane_branch (j : Fin k) {q : GaloisEquivariantPlaneData k d × ℝ × ℝ} (hq : q ∈ plane_parameter_region k d) :
    (q.1.F ⟨q.2.1, q.2.2⟩).IsRoot (plane_coordinate hI hP hk j q) := by
  have hs := (exists_root_family_with_initial_values hI hP hk (d := d) j).choose_spec.2.1 (1, ⟨q, hq⟩)
  rw [parameter_transport_one hI hk q hq] at hs
  simp only [plane_coordinate, hq, ↓reduceDIte]
  exact hs

private theorem root_path_unique (j : Fin k) {q : GaloisEquivariantPlaneData k d × ℝ × ℝ} (hq : q ∈ plane_parameter_region k d)
    (g : unitInterval → ℂ) (hg : Continuous g)
    (hr : ∀ s, ((exists_uniform_bound_of_induction hI hk (s, ⟨q, hq⟩)).1.F (exists_uniform_bound_of_induction hI hk (s, ⟨q, hq⟩)).2).IsRoot (g s))
    (h₀ : g 0 = plane_parameter_coordinate hI hk j ⟨q, hq⟩) : plane_coordinate hI hP hk j q = g 1 := by
  have hs := (exists_root_family_with_initial_values hI hP hk (d := d) j).choose_spec
  have := continuous_root_comparison hP hk (A := unitInterval) (c := fun s => exists_uniform_bound_of_induction hI hk (s, ⟨q, hq⟩))
    (g₁ := fun s => plane_coordinate_path hI hP hk j (s, ⟨q, hq⟩)) (g₂ := g)
    ((continuous_uniform_bound hI hk).comp (Continuous.prodMk_left _)) (hs.1.comp (Continuous.prodMk_left _)) hg
    (fun s => inductive_polynomial_separable hI hk _) (fun s => hs.2.1 _) hr (x₀ := 0) ((hs.2.2 _).trans h₀.symm)
  simp only [plane_coordinate, hq, ↓reduceDIte]
  exact congrFun this 1

private theorem plane_roots_injective {q : GaloisEquivariantPlaneData k d × ℝ × ℝ} (hq : q ∈ plane_parameter_region k d) :
    Function.Injective fun j => plane_coordinate hI hP hk j q := by
  intro j j' h
  simp only [plane_coordinate, hq, ↓reduceDIte] at h
  have hs := (exists_root_family_with_initial_values hI hP hk (d := d) j).choose_spec
  have hs' := (exists_root_family_with_initial_values hI hP hk (d := d) j').choose_spec
  have := continuous_root_comparison hP hk (A := unitInterval) (c := fun s => exists_uniform_bound_of_induction hI hk (s, ⟨q, hq⟩))
    (g₁ := fun s => plane_coordinate_path hI hP hk j (s, ⟨q, hq⟩))
    (g₂ := fun s => plane_coordinate_path hI hP hk j' (s, ⟨q, hq⟩))
    ((continuous_uniform_bound hI hk).comp (Continuous.prodMk_left _)) (hs.1.comp (Continuous.prodMk_left _))
    (hs'.1.comp (Continuous.prodMk_left _))
    (fun s => inductive_polynomial_separable hI hk _) (fun s => hs.2.1 _) (fun s => hs'.2.1 _) (x₀ := 1) h
  have h0 : plane_parameter_coordinate hI hk j ⟨q, hq⟩ = plane_parameter_coordinate hI hk j' ⟨q, hq⟩ :=
    (hs.2.2 ⟨q, hq⟩).symm.trans ((congrFun this 0).trans (hs'.2.2 ⟨q, hq⟩))
  unfold plane_parameter_coordinate at h0
  have sp := depth_mem_slit_plane hI hk q.1 q.2.1 q.2.2
  have ten_101 : ∀ m : ℤ, complex_integer_term k m (log ⟨q.2.1, depth hI hk q.1 q.2.2⟩) ^ k =
      ⟨q.2.1, depth hI hk q.1 q.2.2⟩ := fun m =>
    (complex_integer_term_pow hk _ _).trans (exp_log (slitPlane_ne_zero sp.1))
  have hm := mod_eq_of_complex_term_eq hk (plane_parameter_injective hI hk (ten_101 _) (ten_101 _) sp.2 h0)
  have hj := j.2
  have hj' := j'.2
  unfold Int.ModEq at hm
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj')] at hm
  exact Fin.ext (by exact_mod_cast hm)

private theorem bijective_enumeration_of_roots {q : GaloisEquivariantPlaneData k d × ℝ × ℝ} (hq : q ∈ plane_parameter_region k d) :
    BijOn (fun j => plane_coordinate hI hP hk j q) univ ((q.1.F ⟨q.2.1, q.2.2⟩).rootSet ℂ) := by
  have eva_108 : q.1.F ⟨q.2.1, q.2.2⟩ ≠ 0 := (hq q.2.2).ne_zero
  have hmaps : MapsTo (fun j => plane_coordinate hI hP hk j q) univ ((q.1.F ⟨q.2.1, q.2.2⟩).rootSet ℂ) :=
    fun j _ => (mem_rootSet_of_ne eva_108).2 (by
      rw [coe_aeval_eq_eval]; exact is_root_plane_branch hI hP hk j hq)
  have hinj := plane_roots_injective hI hP hk hq
  refine ⟨hmaps, hinj.injOn, ?_⟩
  have exists_weighted_homogeneous_monic_relation : (q.1.F ⟨q.2.1, q.2.2⟩).natDegree = k := ((hP k d hk).2.2 q.1).1 _ |>.2
  have hcard : ((q.1.F ⟨q.2.1, q.2.2⟩).rootSet ℂ).ncard ≤ k := by
    have : ((q.1.F ⟨q.2.1, q.2.2⟩).rootSet ℂ).ncard = (q.1.F ⟨q.2.1, q.2.2⟩).natDegree := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
        card_rootSet_eq_natDegree (hq q.2.2) (IsAlgClosed.splits _)]
    exact (this.trans exists_weighted_homogeneous_monic_relation).le
  have := Set.eq_of_subset_of_ncard_le (image_subset_iff.2 hmaps) (by
    rw [ncard_image_of_injective _ hinj, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact hcard) (rootSet_finite _ _)
  intro y hy
  rw [← this] at hy
  exact hy

private theorem continuous_at_plane_root (j : Fin k) {q : GaloisEquivariantPlaneData k d × ℝ × ℝ} (hq : q ∈ plane_parameter_region k d) :
    ContinuousAt (plane_coordinate hI hP hk j) q := by
  refine ContinuousOn.continuousAt ?_ ((is_open_plane_parameter_region (d := d) hP hk).mem_nhds hq)
  rw [continuousOn_iff_continuous_domRestrict]
  have hs := (exists_root_family_with_initial_values hI hP hk (d := d) j).choose_spec
  have : (plane_parameter_region k d).domRestrict (plane_coordinate hI hP hk j) = fun q' => plane_coordinate_path hI hP hk j (1, q') := by
    funext q'
    simp [plane_coordinate, q'.2]
  rw [this]
  exact hs.1.comp (Continuous.prodMk_right 1)

private theorem branch_log_formula (j : Fin k) {u : GaloisEquivariantPlaneData k d} {x h : ℝ} (hx : ∀ t, EquivariantDomainMap u x t)
    (hh : h ≤ -plane_height hI hk u) :
    plane_coordinate hI hP hk j (u, x, h) = plane_parameter_value hI hk (u, complex_integer_term k j (log ⟨x, h⟩)) := by
  have hq : (u, x, h) ∈ plane_parameter_region k d := hx
  have hd : depth hI hk u h = h := min_eq_left hh
  have nonvanishing_on_closed_ball_of_frequently : ∀ s, exists_uniform_bound_of_induction hI hk (s, ⟨(u, x, h), hq⟩) = exists_uniform_bound_of_induction hI hk (0, ⟨(u, x, h), hq⟩) := by
    intro s; simp only [exists_uniform_bound_of_induction, hd, sub_self, mul_zero]
  rw [root_path_unique hI hP hk j hq (fun _ => plane_parameter_coordinate hI hk j ⟨(u, x, h), hq⟩) continuous_const
    (fun s => by rw [nonvanishing_on_closed_ball_of_frequently s]; exact is_root_parameter_branch hI hk j _) rfl]
  simp only [plane_parameter_coordinate, hd]

private theorem plane_root_positive (j : Fin k) {u : GaloisEquivariantPlaneData k d} {a h : ℝ} (ha : plane_height hI hk u ≤ a) :
    plane_coordinate hI hP hk j (u, a, h) = plane_parameter_value hI hk (u, complex_integer_term k j (log ⟨a, h⟩)) := by
  have h_le_8549 : ∀ t : ℝ, plane_height hI hk u ≤ ‖(⟨a, t⟩ : ℂ)‖ := fun t =>
    ha.trans ((le_abs_self a).trans (abs_re_le_norm ⟨a, t⟩))
  have hq : (u, a, h) ∈ plane_parameter_region k d := fun t => separable_of_radius_le hI hk (h_le_8549 t)
  have hpos : 0 < a := zero_lt_one.trans_le ((one_le_plane_data_bound hI hk u).trans ha)
  set T : unitInterval → ℂ := fun s => (exists_uniform_bound_of_induction hI hk (s, ⟨(u, a, h), hq⟩)).2 with hT
  have hme_102 : Continuous T :=
    continuous_snd.comp ((continuous_uniform_bound hI hk).comp (continuous_id.prodMk continuous_const))
  have h_mem_787 : ∀ s, T s ∈ slitPlane := fun s => Or.inl hpos
  have adj_101 : ∀ s, T s ≠ 0 := fun s => slitPlane_ne_zero (h_mem_787 s)
  have hLc : Continuous fun s => complex_integer_term k j (log (T s)) :=
    (continuous_complex_integer_term _).comp
      (continuous_iff_continuousAt.2 fun s => (continuousAt_clog (h_mem_787 s)).comp hme_102.continuousAt)
  have ten_101 : ∀ s, complex_integer_term k j (log (T s)) ^ k = T s := fun s => by
    rw [complex_integer_term_pow hk, exp_log (adj_101 s)]
  rw [root_path_unique hI hP hk j hq (fun s => plane_parameter_value hI hk (u, complex_integer_term k j (log (T s))))
    (continuousOn_univ.1 (continuous_root_family hI hk continuousOn_const hLc.continuousOn
      (fun s _ => ten_101 s) (fun s _ => h_le_8549 _)))
    (fun s => (separable_and_root hI hk (ten_101 s) (h_le_8549 _)).2) (by simp [hT, exists_uniform_bound_of_induction, plane_parameter_coordinate])]
  simp [hT, exists_uniform_bound_of_induction]

private theorem plane_root_negative (j : Fin k) {u : GaloisEquivariantPlaneData k d} {a h : ℝ} (ha : plane_height hI hk u ≤ a)
    (hh : 0 < h) :
    plane_coordinate hI hP hk j (u, -a, h) = plane_parameter_value hI hk (u, complex_integer_term k (j - 1) (log ⟨-a, h⟩)) := by
  have h_le_8549 : ∀ t : ℝ, plane_height hI hk u ≤ ‖(⟨-a, t⟩ : ℂ)‖ := fun t =>
    ha.trans ((le_abs_self a).trans (by simpa using abs_re_le_norm (⟨-a, t⟩ : ℂ)))
  have hq : (u, -a, h) ∈ plane_parameter_region k d := fun t => separable_of_radius_le hI hk (h_le_8549 t)
  have hpos : 0 < a := zero_lt_one.trans_le ((one_le_plane_data_bound hI hk u).trans ha)
  set T : unitInterval → ℂ := fun s => (exists_uniform_bound_of_induction hI hk (s, ⟨(u, -a, h), hq⟩)).2 with hT
  have hme_102 : Continuous T :=
    continuous_snd.comp ((continuous_uniform_bound hI hk).comp (continuous_id.prodMk continuous_const))
  have h_mem_787 : ∀ s, -T s ∈ slitPlane := fun s => Or.inl (by simp [hT, exists_uniform_bound_of_induction, hpos])
  have adj_101 : ∀ s, T s ≠ 0 := fun s => neg_ne_zero.1 (slitPlane_ne_zero (h_mem_787 s))
  have hLc : Continuous fun s => complex_integer_term k j (log (-T s) - π * I) :=
    (continuous_complex_integer_term _).comp ((continuous_iff_continuousAt.2 fun s =>
      ContinuousAt.comp (g := log) (f := fun s => -T s) (continuousAt_clog (h_mem_787 s)) hme_102.neg.continuousAt).sub continuous_const)
  have ten_101 : ∀ s, complex_integer_term k j (log (-T s) - π * I) ^ k = T s := fun s => by
    rw [complex_integer_term_pow hk, Complex.exp_sub, exp_log (neg_ne_zero.2 (adj_101 s)), exp_pi_mul_I]
    ring
  have h_loc_13610 : depth hI hk u h < 0 :=
    (min_le_right _ _).trans_lt (by linarith [one_le_plane_data_bound hI hk u])
  rw [root_path_unique hI hP hk j hq (fun s => plane_parameter_value hI hk (u, complex_integer_term k j (log (-T s) - π * I)))
    (continuousOn_univ.1 (continuous_root_family hI hk continuousOn_const hLc.continuousOn
      (fun s _ => ten_101 s) (fun s _ => h_le_8549 _)))
    (fun s => (separable_and_root hI hk (ten_101 s) (h_le_8549 _)).2)]
  · have h1 : T 1 = ⟨-a, h⟩ := by simp [hT, exists_uniform_bound_of_induction]
    simp only [h1]
    rw [log_neg_sub_pi_mul_i_of_im_pos (T := ⟨-a,         h⟩) hh, complex_integer_term_sub_two_pi_mul_i]
  · have h0 : T 0 = ⟨-a, depth hI hk u h⟩ := by simp [hT, exists_uniform_bound_of_induction]
    simp only [h0]
    rw [log_neg_sub_pi_mul_i_of_im_neg (T := ⟨-a, depth hI hk           u h⟩) h_loc_13610]
    rfl
private def plane_permutation_condition (u : GaloisEquivariantPlaneData k d) (a b h : ℝ) (σ : Perm (Fin k)) : Prop :=
  ∀ j, ∃ η : ℝ → ℂ, ContinuousOn η (Icc a b) ∧ (∀ x ∈ Icc a b, (u.F ⟨x, h⟩).IsRoot (η x)) ∧
    η a = plane_coordinate hI hP hk j (u, a, h) ∧ η b = plane_coordinate hI hP hk (σ j) (u, b, h)

private theorem exists_root_permutation {u : GaloisEquivariantPlaneData k d} {a b h : ℝ} (hA : SmallRangeSequence u a b h) :
    ∃ σ, plane_permutation_condition hI hP hk u a b h σ := by
  classical
  have hla : (u, a, h) ∈ plane_parameter_region k d := fun t => (hA.2.1 t).1
  have hlb : (u, b, h) ∈ plane_parameter_region k d := fun t => (hA.2.1 t).2
  have hc : Continuous fun x : ℝ => (u, (⟨x, h⟩ : ℂ)) := continuous_const.prodMk (continuous_complex_mk continuous_id continuous_const)
  have key : ∀ j, ∃ η : ℝ → ℂ, ContinuousOn η (Icc a b) ∧
      (∀ x ∈ Icc a b, (u.F ⟨x, h⟩).IsRoot (η x)) ∧ η a = plane_coordinate hI hP hk j (u, a, h) := by
    intro j
    have hmem : ∀ s : unitInterval, a + (s : ℝ) * (b - a) ∈ Icc a b := fun s =>
      ⟨le_add_of_nonneg_right (mul_nonneg s.2.1 (sub_nonneg.2 hA.1)), by
        nlinarith [s.2.1, s.2.2, sub_nonneg.2 hA.1]⟩
    obtain ⟨G, hG, h_mem_2016, hne_106⟩ := separable_root_homotopy_lift hP hk (A := Unit)
      (fun z => (u, (⟨a + (z.1 : ℝ) * (b - a), h⟩ : ℂ))) (fun _ => plane_coordinate hI hP hk j (u, a, h))
      (hc.comp ((continuous_const.add (continuous_subtype_val.mul continuous_const)).comp
        continuous_fst)) continuous_const (fun z => hA.2.2 _ (hmem z.1))
      (fun _ => by simpa using is_root_plane_branch hI hP hk j hla)
    refine ⟨fun x => G (projIcc 0 1 zero_le_one ((x - a) / (b - a)), ()), ?_, ?_, ?_⟩
    · exact (hG.comp ((continuous_projIcc.comp ((continuous_id.sub continuous_const).div_const _)).prodMk
        continuous_const)).continuousOn
    · intro x hx
      have := h_mem_2016 (projIcc 0 1 zero_le_one ((x - a) / (b - a)), ())
      simpa only [affine_proj_icc_eq hx] using this
    · simpa using hne_106 ()
  choose η hη hr ha using key
  have hb : ∀ j, ∃ j', η j b = plane_coordinate hI hP hk j' (u, b, h) := by
    intro j
    obtain ⟨j', -, hj'⟩ := (bijective_enumeration_of_roots hI hP hk hlb).2.2
      ((mem_rootSet_of_ne (hA.2.2 b ⟨hA.1, le_rfl⟩).ne_zero).2
        (by rw [coe_aeval_eq_eval]; exact hr j b ⟨hA.1, le_rfl⟩))
    exact ⟨j', hj'.symm⟩
  choose τ hτ using hb
  have hinj : Function.Injective τ := by
    intro j j' e
    have h_loc_12697 : MapsTo (fun x => a + b - x) (Icc a b) (Icc a b) := fun x hx =>
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h_loc_16502 : Continuous fun x : ℝ => a + b - x := continuous_const.sub continuous_id
    have := continuous_root_comparison_1 hP hk hA.1 (c := fun x => (u, (⟨a + b - x, h⟩ : ℂ)))
      (g₁ := fun x => η j (a + b - x)) (g₂ := fun x => η j' (a + b - x))
      (hc.comp h_loc_16502).continuousOn ((hη j).comp h_loc_16502.continuousOn h_loc_12697)
      ((hη j').comp h_loc_16502.continuousOn h_loc_12697) (fun x hx => hA.2.2 _ (h_loc_12697 hx))
      (fun x hx => hr j _ (h_loc_12697 hx)) (fun x hx => hr j' _ (h_loc_12697 hx))
      (by show η j (a + b - a) = η j' (a + b - a); rw [add_sub_cancel_left, hτ, hτ, e])
    simp only [add_sub_cancel_right] at this
    exact plane_roots_injective hI hP hk hla ((ha j).symm.trans (this.trans (ha j')))
  exact ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hinj),
    fun j => ⟨η j, hη j, hr j, ha j, hτ j⟩⟩

open scoped Classical in
private def plane_order_permutation (u : GaloisEquivariantPlaneData k d) (a b h : ℝ) : Perm (Fin k) :=
  if H : ∃ σ, plane_permutation_condition hI hP hk u a b h σ then H.choose else 1

private theorem plane_order_permutation_spec {u : GaloisEquivariantPlaneData k d} {a b h : ℝ} (hA : SmallRangeSequence u a b h) :
    plane_permutation_condition hI hP hk u a b h (plane_order_permutation hI hP hk u a b h) := by
  unfold plane_order_permutation
  split_ifs with H
  · exact H.choose_spec
  · exact absurd (exists_root_permutation hI hP hk hA) H

private theorem root_continuation_eq_permutation {u : GaloisEquivariantPlaneData k d} {a b h : ℝ} (hA : SmallRangeSequence u a b h) {j j' : Fin k}
    {η : ℝ → ℂ} (hη : ContinuousOn η (Icc a b)) (hr : ∀ x ∈ Icc a b, (u.F ⟨x, h⟩).IsRoot (η x))
    (ha : η a = plane_coordinate hI hP hk j (u, a, h)) (hb : η b = plane_coordinate hI hP hk j' (u, b, h)) :
    plane_order_permutation hI hP hk u a b h j = j' := by
  obtain ⟨η', complex_coordinates, hr', ha', hb'⟩ := plane_order_permutation_spec hI hP hk hA j
  have e := continuous_root_comparison_1 hP hk hA.1 (c := fun x => (u, (⟨x, h⟩ : ℂ)))
    (continuous_const.prodMk (continuous_complex_mk continuous_id continuous_const)).continuousOn complex_coordinates hη
    (fun x hx => hA.2.2 x hx) hr' hr (ha'.trans ha.symm)
  exact plane_roots_injective hI hP hk (q := (u, b, h)) (fun t => (hA.2.1 t).2) (hb'.symm.trans (e.trans hb))

private theorem plane_permutation_eq_one (u : GaloisEquivariantPlaneData k d) :
    ∀ᶠ h in atBot, ∀ a b, SmallRangeSequence u a b h → plane_order_permutation hI hP hk u a b h = 1 := by
  filter_upwards [eventually_le_atBot (-plane_height hI hk u)] with h hh a b hA
  have hneg : h < 0 := hh.trans_lt (by linarith [one_le_plane_data_bound hI hk u])
  have h_le_8549 : ∀ x : ℝ, plane_height hI hk u ≤ ‖(⟨x, h⟩ : ℂ)‖ := fun x => by
    have := abs_im_le_norm (⟨x, h⟩ : ℂ)
    simp only at this
    linarith [neg_le_abs h]
  have h_mem_787 : ∀ x : ℝ, (⟨x, h⟩ : ℂ) ∈ slitPlane := fun x => Or.inr hneg.ne
  refine Equiv.ext fun j => ?_
  have ten_101 : ∀ x : ℝ, complex_integer_term k j (log ⟨x, h⟩) ^ k = ⟨x, h⟩ := fun x => by
    rw [complex_integer_term_pow hk, exp_log (slitPlane_ne_zero (h_mem_787 x))]
  have hLc : Continuous fun x : ℝ => complex_integer_term k j (log ⟨x, h⟩) :=
    (continuous_complex_integer_term _).comp (continuous_iff_continuousAt.2 fun x =>
      ContinuousAt.comp (g := Complex.log) (continuousAt_clog (h_mem_787 x)) (continuous_complex_mk continuous_id continuous_const).continuousAt)
  rw [Perm.one_apply]
  exact root_continuation_eq_permutation hI hP hk hA (η := fun x => plane_parameter_value hI hk (u, complex_integer_term k j (log ⟨x, h⟩)))
    (continuous_root_family hI hk continuousOn_const hLc.continuousOn (fun x _ => ten_101 x)
      (fun x _ => h_le_8549 x))
    (fun x _ => (separable_and_root hI hk (ten_101 x) (h_le_8549 x)).2)
    (branch_log_formula hI hP hk j (fun t => (hA.2.1 t).1) hh).symm
    (branch_log_formula hI hP hk j (fun t => (hA.2.1 t).2) hh).symm

private theorem plane_permutation_same_cycle (u : GaloisEquivariantPlaneData k d) : ∀ᶠ a in atTop, SmallRangeSequence u (-a) a a ∧
    ∀ j j', (plane_order_permutation hI hP hk u (-a) a a).SameCycle j j' := by
  filter_upwards [eventually_ge_atTop (plane_height hI hk u)] with a ha
  have hpos : 0 < a := zero_lt_one.trans_le ((one_le_plane_data_bound hI hk u).trans ha)
  have twisted_real_part_cosine_bound : ∀ x t : ℝ, |x| = a → plane_height hI hk u ≤ ‖(⟨x, t⟩ : ℂ)‖ := fun x t hx => by
    have := abs_re_le_norm (⟨x, t⟩ : ℂ)
    simp only at this
    linarith
  have has_fderiv_at_im_of_has_deriv_at : ∀ x : ℝ, plane_height hI hk u ≤ ‖(⟨x, a⟩ : ℂ)‖ := fun x => by
    have := abs_im_le_norm (⟨x, a⟩ : ℂ)
    simp only at this
    rw [abs_of_pos hpos] at this
    linarith
  have hA : SmallRangeSequence u (-a) a a := ⟨by linarith, fun t =>
    ⟨separable_of_radius_le hI hk (twisted_real_part_cosine_bound _ t (by simp [abs_of_pos hpos])),
      separable_of_radius_le hI hk (twisted_real_part_cosine_bound _ t (abs_of_pos hpos))⟩,
    fun x _ => separable_of_radius_le hI hk (has_fderiv_at_im_of_has_deriv_at x)⟩
  refine ⟨hA, ?_⟩
  set σ := plane_order_permutation hI hP hk u (-a) a a with hσ
  have h_mem_787 : ∀ x : ℝ, (⟨x, a⟩ : ℂ) ∈ slitPlane := fun x => Or.inr hpos.ne'
  have ten_101 : ∀ (m : ℤ) (x : ℝ), complex_integer_term k m (log ⟨x, a⟩) ^ k = ⟨x, a⟩ := fun m x => by
    rw [complex_integer_term_pow hk, exp_log (slitPlane_ne_zero (h_mem_787 x))]
  have exists_square_parameter_configuration : ∀ j : Fin k, ((σ j : ℕ) : ℤ) ≡ (j : ℤ) - 1 [ZMOD k] := by
    intro j
    have hLc : Continuous fun x : ℝ => complex_integer_term k ((j : ℤ) - 1) (log ⟨x, a⟩) :=
      (continuous_complex_integer_term _).comp (continuous_iff_continuousAt.2 fun x =>
        ContinuousAt.comp (g := Complex.log) (continuousAt_clog (h_mem_787 x)) (continuous_complex_mk continuous_id continuous_const).continuousAt)
    obtain ⟨η', complex_coordinates, hr', ha', hb'⟩ := plane_order_permutation_spec hI hP hk hA j
    have e := continuous_root_comparison_1 hP hk hA.1 (c := fun x => (u, (⟨x, a⟩ : ℂ)))
      (g₂ := fun x => plane_parameter_value hI hk (u, complex_integer_term k ((j : ℤ) - 1) (log ⟨x, a⟩)))
      (continuous_const.prodMk (continuous_complex_mk continuous_id continuous_const)).continuousOn complex_coordinates
      (continuous_root_family hI hk continuousOn_const hLc.continuousOn (fun x _ => ten_101 _ x)
        (fun x _ => has_fderiv_at_im_of_has_deriv_at x))
      (fun x hx => hA.2.2 x hx) hr' (fun x _ => (separable_and_root hI hk (ten_101 _ x) (has_fderiv_at_im_of_has_deriv_at x)).2)
      (ha'.trans (plane_root_negative hI hP hk j ha hpos))
    rw [hb', plane_root_positive hI hP hk _ ha] at e
    exact mod_eq_of_complex_term_eq hk (plane_parameter_injective hI hk (ten_101 _ a) (ten_101 _ a) (has_fderiv_at_im_of_has_deriv_at a) e)
  have h_loc_11490 : ∀ (n : ℕ) (j : Fin k), (((σ ^ n) j : ℕ) : ℤ) ≡ (j : ℤ) - n [ZMOD k] := by
    intro n
    induction n with
    | zero => intro j; simp [Int.ModEq.refl]
    | succ n ih =>
      intro j
      rw [pow_succ', Perm.mul_apply]
      have := (exists_square_parameter_configuration ((σ ^ n) j)).trans ((ih j).sub_right 1)
      push_cast
      convert this using 1
      ring
  intro j j'
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = ((j : ℤ) - j') % k :=
    ⟨_, Int.toNat_of_nonneg (Int.emod_nonneg _ hk'.ne')⟩
  refine ⟨n, ?_⟩
  rw [zpow_natCast]
  apply Fin.ext
  have h1 := h_loc_11490 n j
  rw [hn] at h1
  have h2 : (j : ℤ) - ((j : ℤ) - j') % k ≡ j' [ZMOD k] := by
    have h3 : (j : ℤ) - ((j : ℤ) - j') % k ≡ (j : ℤ) - ((j : ℤ) - j') [ZMOD k] :=
      Int.ModEq.sub_left _ (Int.mod_modEq _ _)
    simpa using h3
  have h4 := h1.trans h2
  have e1 := Int.emod_eq_of_lt (a := (((σ ^ n) j : ℕ) : ℤ)) (b := (k : ℤ))
    (by positivity) (by exact_mod_cast ((σ ^ n) j).2)
  have e2 := Int.emod_eq_of_lt (a := ((j' : ℕ) : ℤ)) (b := (k : ℤ)) (by positivity)
    (by exact_mod_cast j'.2)
  unfold Int.ModEq at h4
  omega

private def valuation_comparison_of_linear_forms : Frame k d where
  Y := plane_coordinate hI hP hk
  M := plane_order_permutation hI hP hk
  line _ _ _ hl := ⟨bijective_enumeration_of_roots hI hP hk hl, fun j => continuous_at_plane_root hI hP hk j hl,
    eventually_equivariant_domain_map_2 hP hk hl⟩
  cross _ _ _ _ j hA := plane_order_permutation_spec hI hP hk hA j
  low := plane_permutation_eq_one hI hP hk
  top := plane_permutation_same_cycle hI hP hk

end Frame

theorem uniform_arithmetic_estimate_holds : uniform_arithmetic_estimate_1 := fun hI hP _ _ hk => ⟨valuation_comparison_of_linear_forms hI hP hk⟩

end w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace
