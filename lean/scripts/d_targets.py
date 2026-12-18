"""Extend the unchanged integration enumeration to all modules of the D solution."""
from pathlib import Path
import sys, re, json
def lines(name):
    return Path(name).read_text().splitlines()
def put(name, data):
    p = Path(name)
    b = ("\n".join(data)+"\n").encode()
    if "--check" in sys.argv:
        assert b == p.read_bytes(), name
    else:
        p.write_bytes(b)
base = set(lines("scripts/modules.txt"))
seen = set()
names = lines("scripts/targets.txt")
def walk(mod):
    if mod in seen or mod.startswith("Mathlib."): return
    assert mod.split(".")[0] not in {"Solution","Challenge","ChallengeD","Integration"}, mod
    assert mod != "LaneJ.Targets", mod
    seen.add(mod)
    txt = Path(mod.replace(".", "/")+".lean").read_text()
    assert not re.search(r"\b(sorry|sorryAx|admit|axiom|native_decide|ofReduceBool|unsafe|debug\.skipKernelTC)\b",txt),mod
    for dep in re.findall(r"^(?:(?:public|private|meta|all)\s+)*import\s+([\w.]+)",txt,re.M):
        walk(dep)
    if mod in base: return
    ns = "TwoD.D" if mod.startswith("LaneD") else "TwoD"
    assert re.findall(r"^namespace ([\w.]+)$",txt,re.M) == [ns],mod
    names.extend(ns+"."+n for n in re.findall(r"^(?:theorem|lemma|def|abbrev|structure|instance|inductive) (\S+)",txt,re.M))
walk("SolutionD")
assert len(set(names))==len(names)
expected = {"SolutionD","StatementsD","LaneD"} | {"LaneD."+p.stem for p in Path("LaneD").glob("*.lean")}
assert seen-base==expected, (seen-base)^expected
mods = sorted(base|seen)
core = lines("scripts/core.txt")
d = json.loads(Path("comparatorD.json").read_bytes())["theorem_names"]
for n in d:
    if n in names:
        core.extend([n, "TwoD.D."+n[5].lower()+n[6:]])
    else:
        assert n=="TwoD.TheoremD" and "--checkpoint" in sys.argv
        print("OPEN",n)
core.extend("TwoD.D."+n for n in ["channel","stationary","compose","complete_positive","many_bell","effect_entry","score_of_extensions","err_path","err_path_hs","extra","one_patch","unit_intersection","density_distance","harnack","budget_time","line_selection","monitor_hc","save_channel","save_step","save_time","register_induction","branch_extension","has_extensions","gate_state","raw_frame","mesh_ready","uniform_split","split_rate","branch_interval","uniform_branches","distant_change","cut_difference","cut_offsite","other_walls","thin_ready","basis_close","filter_close","idle_flows","gate_count","gate_weights","gate_match","reduced_floor","complete_recovery","recover_inside","named_restore","recover_exterior","exterior_extract","representation","coast_patch","island_map","island_product","rotated_fill","patterns_repair","uniform_pattern","state_split","retained_quad","retained_trace","joint_row","split_read","record_pairs","record_normalized","junction_records","wide_contract","paired_channel","routed_action","repair_channel","split_records","price_rate","time_exponent","simultaneous","interval_patches","projections_commute","panel_form","strip_all","simultaneous_panels","dress_eq","common_weight","substitute_panel","free_exterior","track_path","tangent_bound","frame_left","frame_right","wall_echo","track_evolution","track_U","cut_corridor","cut_track","restoration","sweep_kick","single_swap","sweep_track","pair_tracked","patch_half","after_swap","patch_estimate","strip_l1","short_interpolate","tested_prod","short_error","norming","half_interpolate","tested_tensor","powM_tensor","thermal_err","joint_error","recovery","klein","entropy_ac","entropy_deriv","joint_cost","volume_cost","production_ae","entropy_time","response_bound","generator_harnack","amplified_floor","line_floor","entropy_line"] if "TwoD.D."+n in names)
assert set(core)<=set(names),set(core)-set(names)
put("scripts/modulesD.txt",mods)
put("scripts/targetsD.txt",names)
put("scripts/coreD.txt",core)
put("scripts/AuditD.lean",["import Solution","import SolutionD",""]+["#print axioms "+n for n in names])
put("scripts/PrintD.lean",["import SolutionD",""]+["#check "+n for n in core[8:]]+["#print "+n+"_statement" for n in d])
print(len(names),"source declarations in",len(mods),"proof modules")
print(len(core),"core theorems for export")
print("LaneD dependencies:",len(seen),"modules including SolutionD")
