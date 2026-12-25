package main

func run(which, times int, sec [][]byte) result {
	switch {
	case which >= 1 && which <= 5:
		return sliceBench(which, times, sec)
	case which >= 6 && which <= 9:
		return mapBench(which, times, sec)
	case which == 10:
		return heapBench(times, sec)
	case which >= 12 && which <= 17:
		return stringBench(which, times, sec)
	case which >= 18 && which <= 21:
		return strconvBench(which, times, sec)
	case which == 22 || which == 23:
		return utf8Bench(which, times, sec)
	case which >= 24 && which <= 27:
		return mathBench(which, times, sec)
	case which >= 28 && which <= 32:
		return bigBench(which, times, sec)
	case which == 33 || which == 34:
		return randBench(which, times, sec)
	case which == 35:
		return bitsBench(which, times, sec)
	case which >= 36 && which <= 39:
		return hashBench(which, times, sec)
	case which >= 40 && which <= 69:
		return cryptoBench(which, times, sec)
	case which >= 70 && which <= 85:
		return encodingBench(which, times, sec)
	case which >= 86 && which <= 94:
		return compressBench(which, times, sec)
	case which >= 95 && which <= 98:
		return archiveBench(which, times, sec)
	case which >= 99 && which <= 105:
		return imageBench(which, times, sec)
	case which >= 106 && which <= 108:
		return regexpBench(which, times, sec)
	case which == 109 || which == 110:
		return templateBench(which, times, sec)
	case which >= 111 && which <= 131:
		return miscBench(which, times, sec)
	}
	return result{}
}
