#[path = "../../shared/rust/io.rs"]
mod io;

struct Body {
    x: [f64; 3],
    v: [f64; 3],
    mass: f64,
}

const DAY: f64 = 0.01;
const YEAR: f64 = 365.24;
const SUN: f64 = 4.0 * std::f64::consts::PI * std::f64::consts::PI;

const PLANETS: [([f64; 3], [f64; 3], f64); 5] = [
    (
        [0.0, 0.0, 0.0],
        [0.0, 0.0, 0.0],
        1.0,
    ),
    (
        [4.84143144246472090e+00, -1.16032004402742839e+00, -1.03622044471123109e-01],
        [1.66007664274403694e-03, 7.69901118419740425e-03, -6.90460016972063023e-05],
        9.54791938424326609e-04,
    ),
    (
        [8.34336671824457987e+00, 4.12479856412430479e+00, -4.03523417114321381e-01],
        [-2.76742510726241176e-03, 4.99852801234917238e-03, 2.30417297573763929e-05],
        2.85885980666130812e-04,
    ),
    (
        [1.28943695621391310e+01, -1.51111514016986312e+01, -2.23307578892655734e-01],
        [2.96460137564761618e-03, 2.37847173959480950e-03, -2.96589568540237556e-05],
        4.36624404335156298e-05,
    ),
    (
        [1.53796971148509165e+01, -2.59193146099879641e+01, 1.79258772950371181e-01],
        [2.68067772490389322e-03, 1.62824170038242295e-03, -9.51592254519715870e-05],
        5.15138902046611451e-05,
    ),
];

fn start() -> [Body; 5] {
    let mut bodies = PLANETS.map(|(x, v, mass)| Body { x, v: v.map(|v| v * YEAR), mass: mass * SUN });
    for k in 0..3 {
        let p: f64 = bodies.iter().map(|b| b.v[k] * b.mass).sum();
        bodies[0].v[k] = -p / bodies[0].mass;
    }
    bodies
}

fn apart(a: &Body, b: &Body) -> ([f64; 3], f64) {
    let d = [a.x[0] - b.x[0], a.x[1] - b.x[1], a.x[2] - b.x[2]];
    (d, d[0] * d[0] + d[1] * d[1] + d[2] * d[2])
}

fn advance(bodies: &mut [Body; 5]) {
    for i in 0..5 {
        let (head, rest) = bodies.split_at_mut(i + 1);
        let a = &mut head[i];
        for b in rest {
            let (d, far) = apart(a, b);
            let pull = DAY / (far * far.sqrt());
            let (to_a, to_b) = (a.mass * pull, b.mass * pull);
            for k in 0..3 {
                a.v[k] -= d[k] * to_b;
                b.v[k] += d[k] * to_a;
            }
        }
    }
    for b in bodies {
        for k in 0..3 {
            b.x[k] += DAY * b.v[k];
        }
    }
}

fn energy(bodies: &[Body; 5]) -> f64 {
    let mut e = 0.0;
    for (i, a) in bodies.iter().enumerate() {
        e += 0.5 * a.mass * (a.v[0] * a.v[0] + a.v[1] * a.v[1] + a.v[2] * a.v[2]);
        for b in &bodies[i + 1..] {
            e -= a.mass * b.mass / apart(a, b).1.sqrt();
        }
    }
    e
}

fn main() {
    let mut bodies = start();
    for _ in 0..io::number() {
        advance(&mut bodies);
    }
    println!("{}", (energy(&bodies) * 1e9) as i64);
}
